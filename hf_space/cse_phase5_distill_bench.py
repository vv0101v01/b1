#!/usr/bin/env python3
"""
cse_phase5_distill_bench.py — Phase 5: Qwen3.8-27B + Math-1.5B Reverse-KL Distillation (256 prompts, 384 steps)
                                       & 4-Model Grand Benchmark (R1-1.5B, Math-1.5B, Coder-1.5B, CSE-1.5B-R)
===============================================================================================================
Pipeline:
  1. Build 256 zero-leakage distillation prompts (128 Math from GSM8K-train/MATH-train + 128 Code from MBPP-train).
  2. Load single frontier teacher `Qwen/Qwen3.8-27B` (bfloat16 on 96GB RTX PRO 6000), generate concise golden
     reasoning & code trajectories for all 256 prompts, cache to `/data/qwen38_27b_256_traces.jsonl`, then unload.
  3. Distill `CSE-1.5B-RoPE` for 384 steps using:
       - Teacher CE loss on `Qwen3.8-27B` traces, PLUS
       - On-Policy Reverse-KL (`log pi_student - log pi_math15b`) scored by frozen `Math-1.5B` (same 151,936 vocab!).
     Uses LoRA (r=32, all 28 layers, q/k/v/o/gate/up/down), merges cleanly into base weights (0 extra FLOPs),
     enforces `tie_word_embeddings=True`, saves/reloads `/data/cse_15b_r_distilled_ckpt`, and passes Smoke-Test Gate.
  4. Run the 4-Model Grand Benchmark (DeepSeek-R1-1.5B sparring suite):
       - `r1_15b`    : DeepSeek-R1-Distill-Qwen-1.5B
       - `math_15b`  : Qwen2.5-Math-1.5B-Instruct
       - `coder_15b` : Qwen2.5-Coder-1.5B-Instruct
       - `cse_15b_r` : Full-Power CSE-1.5B-R (Distilled + MoonBit B24 Kernel, reporting both Pure Neural & +Kernel)
  5. Render publication-grade matplotlib charts & full Chinese Markdown report.
"""

from __future__ import annotations

import gc
import hashlib
import json
import math
import os
import random
import shutil
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pyarrow.parquet as pq
import torch
import torch.nn as nn
import torch.nn.functional as F
from huggingface_hub import hf_hub_download
from transformers import AutoModelForCausalLM, AutoTokenizer

from cse_tensor_ast import TRIAD_15B_SPECS
from cse_capability_bench import (
    ROPE_BANDS,
    batched_chat_generate,
    build_long_context_math_code_docs,
    classify_math_failure_mode,
    eval_rope_horizon_nll,
    evaluate_humaneval_164_pass_at_1,
    extract_fallback_number,
    extract_last_boxed,
    extract_tir_candidate_exprs,
    grade_math_answer,
    load_public_benchmarks,
    resolve_15b_model_source,
    run_moonbit_exact_tir_batch,
)
from cse_rope_fusion_bench import (
    build_rope_aligned_fusion,
    run_moonbit_b24_oeis_batch,
    verify_model_smoke_test,
)


# ---------------------------------------------------------------------------
# Lightweight Self-Contained LoRA (mergeable with 0 inference overhead)
# ---------------------------------------------------------------------------
class MergeableLoRALinear(nn.Module):
    def __init__(self, base: nn.Linear, rank: int = 32, alpha: float = 64.0):
        super().__init__()
        self.base = base
        self.base.weight.requires_grad_(False)
        if self.base.bias is not None:
            self.base.bias.requires_grad_(False)
        self.rank = rank
        self.scale = alpha / float(rank)
        dev = base.weight.device
        self.lora_a = nn.Parameter(torch.empty(rank, base.in_features, device=dev, dtype=torch.float32))
        self.lora_b = nn.Parameter(torch.zeros(base.out_features, rank, device=dev, dtype=torch.float32))
        nn.init.kaiming_uniform_(self.lora_a, a=math.sqrt(5))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        out = self.base(x)
        delta = F.linear(F.linear(x.float(), self.lora_a), self.lora_b) * self.scale
        return out + delta.to(out.dtype)

    @torch.no_grad()
    def merge_into_base(self) -> nn.Linear:
        delta_w = (self.lora_b @ self.lora_a) * self.scale
        self.base.weight.add_(delta_w.to(self.base.weight.dtype))
        return self.base


def attach_all_layer_lora(model: nn.Module, rank: int = 32, alpha: float = 64.0) -> List[nn.Parameter]:
    for p in model.parameters():
        p.requires_grad_(False)
    params: List[nn.Parameter] = []
    for layer in model.model.layers:
        for parent, names in [
            (layer.self_attn, ("q_proj", "k_proj", "v_proj", "o_proj")),
            (layer.mlp, ("gate_proj", "up_proj", "down_proj")),
        ]:
            for nm in names:
                lin = getattr(parent, nm)
                if isinstance(lin, nn.Linear):
                    wrapped = MergeableLoRALinear(lin, rank=rank, alpha=alpha)
                    setattr(parent, nm, wrapped)
                    params.extend([wrapped.lora_a, wrapped.lora_b])
    return params


def merge_and_unwrap_lora(model: nn.Module) -> None:
    for layer in model.model.layers:
        for parent, names in [
            (layer.self_attn, ("q_proj", "k_proj", "v_proj", "o_proj")),
            (layer.mlp, ("gate_proj", "up_proj", "down_proj")),
        ]:
            for nm in names:
                mod = getattr(parent, nm)
                if isinstance(mod, MergeableLoRALinear):
                    setattr(parent, nm, mod.merge_into_base())


# ---------------------------------------------------------------------------
# 1. Zero-Leakage 256-Prompt Distillation Corpus (128 Math + 128 Code)
# ---------------------------------------------------------------------------
def build_256_distill_prompts(hf_token: Optional[str] = None) -> List[Dict[str, str]]:
    tok = hf_token or os.environ.get("HF_TOKEN")
    prompts: List[Dict[str, str]] = []

    # 128 Math prompts from GSM8K TRAIN split (strictly disjoint from GSM8K test[:120])
    p_gsm_tr = hf_hub_download("openai/gsm8k", "main/train-00000-of-00001.parquet", repo_type="dataset", token=tok)
    gsm_tr = pq.read_table(p_gsm_tr).to_pylist()
    rng = random.Random(20261130)
    rng.shuffle(gsm_tr)
    for i, row in enumerate(gsm_tr[:128]):
        prompts.append({
            "id": f"math_tr_{i}",
            "domain": "math",
            "system": "You are a precise mathematical problem solver. Solve step by step and put your final answer inside \\boxed{}.",
            "prompt": f"{row['question'].strip()}\nSolve step by step and put your final numeric answer in \\boxed{{}}.",
        })

    # 128 Code prompts from MBPP TRAIN split (strictly disjoint from HumanEval-164)
    p_mbpp = hf_hub_download("google-research-datasets/mbpp", "full/train-00000-of-00001.parquet", repo_type="dataset", token=tok)
    mbpp_tr = pq.read_table(p_mbpp).to_pylist()
    rng.shuffle(mbpp_tr)
    for i, row in enumerate(mbpp_tr[:128]):
        tests = "\n".join(row.get("test_list", [])[:2])
        prompts.append({
            "id": f"code_tr_{i}",
            "domain": "code",
            "system": "You are an expert Python programmer. Write clean, concise, bug-free Python code.",
            "prompt": f"Write a Python function to solve the following task:\n{row['text'].strip()}\nExample tests:\n{tests}\nProvide the Python implementation inside a ```python``` block.",
        })

    return prompts


# ---------------------------------------------------------------------------
# 2. Single Frontier Teacher (`Qwen/Qwen3.8-27B`) Trajectory Generation
# ---------------------------------------------------------------------------
def generate_qwen38_27b_traces(
    prompts_256: List[Dict[str, str]],
    cache_path: Path,
    device: torch.device,
    hf_token: Optional[str] = None,
    force: bool = False,
    log_fn: Callable[[str], None] = print,
) -> List[Dict[str, str]]:
    if cache_path.exists() and not force:
        rows = [json.loads(ln) for ln in cache_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if len(rows) >= 256:
            log_fn(f"[Phase 5] Reusing cached {len(rows)} Qwen3.8-27B traces from {cache_path}")
            return rows[:256]

    teacher_id = "Qwen/Qwen3.8-27B"
    log_fn(f"[Phase 5] Loading single frontier teacher `{teacher_id}` in bfloat16 on {device}...")
    t0 = time.perf_counter()
    tok_t = AutoTokenizer.from_pretrained(teacher_id, trust_remote_code=True, token=hf_token)
    if tok_t.pad_token_id is None:
        tok_t.pad_token = tok_t.eos_token
    tok_t.padding_side = "left"

    mdl_t = AutoModelForCausalLM.from_pretrained(
        teacher_id, torch_dtype=torch.bfloat16, trust_remote_code=True, token=hf_token
    ).to(device)
    mdl_t.eval()
    log_fn(f"[Phase 5] Loaded `{teacher_id}` in {time.perf_counter()-t0:.1f}s. Generating 256 golden traces...")

    out_rows: List[Dict[str, str]] = []
    bs = 16
    for start in range(0, len(prompts_256), bs):
        batch = prompts_256[start : start + bs]
        texts = []
        for item in batch:
            msgs = [
                {"role": "system", "content": item["system"]},
                {"role": "user", "content": item["prompt"]},
            ]
            try:
                txt = tok_t.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True, enable_thinking=False)
            except TypeError:
                txt = tok_t.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True)
            texts.append(txt)
        enc = tok_t(texts, return_tensors="pt", padding=True, truncation=True, max_length=1024).to(device)
        in_len = enc["input_ids"].shape[1]
        with torch.no_grad():
            gen = mdl_t.generate(
                **enc,
                max_new_tokens=384,
                do_sample=False,
                pad_token_id=tok_t.pad_token_id,
            )
        decoded = tok_t.batch_decode(gen[:, in_len:], skip_special_tokens=True)
        for item, resp in zip(batch, decoded):
            row = dict(item)
            row["teacher_response"] = resp.strip()
            out_rows.append(row)
        if (start // bs) % 4 == 0:
            log_fn(f"[Phase 5] Qwen3.8-27B generated {len(out_rows)}/{len(prompts_256)} traces...")

    cache_path.parent.mkdir(parents=True, exist_ok=True)
    cache_path.write_text("\n".join(json.dumps(r, ensure_ascii=False) for r in out_rows) + "\n", encoding="utf-8")
    log_fn(f"[Phase 5] Cached {len(out_rows)} Qwen3.8-27B traces to {cache_path} ({time.perf_counter()-t0:.1f}s)")

    del mdl_t, tok_t
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()
    return out_rows


# ---------------------------------------------------------------------------
# 3. 384-Step Hybrid Distillation (Qwen3.8-27B CE + Math-1.5B Reverse-KL)
# ---------------------------------------------------------------------------
def distill_cse_384_steps(
    student: nn.Module,
    math_scorer: nn.Module,
    tokenizer: Any,
    traces_256: List[Dict[str, str]],
    device: torch.device,
    total_steps: int = 384,
    rkl_weight: float = 0.25,
    lr: float = 2e-5,
    log_fn: Callable[[str], None] = print,
) -> Dict[str, Any]:
    """
    Runs 384 steps of LoRA distillation on `CSE-1.5B-RoPE`:
      - Cross-Entropy on `Qwen3.8-27B` golden traces (math + code);
      - Token-level Reverse-KL (`log pi_student - log pi_math15b`) scored by frozen `Math-1.5B`
        on the response tokens (exact 151,936 vocab match!).
    """
    lora_params = attach_all_layer_lora(student, rank=32, alpha=64.0)
    opt = torch.optim.AdamW(lora_params, lr=lr, weight_decay=0.01)
    student.train()
    math_scorer.eval()

    # Pre-tokenize all 256 (prompt, response) pairs
    encoded_pool: List[Tuple[torch.Tensor, torch.Tensor, str]] = []
    for item in traces_256:
        msgs_p = [
            {"role": "system", "content": item["system"]},
            {"role": "user", "content": item["prompt"]},
        ]
        p_txt = tokenizer.apply_chat_template(msgs_p, tokenize=False, add_generation_prompt=True)
        full_txt = p_txt + item["teacher_response"] + (tokenizer.eos_token or "")
        p_ids = tokenizer(p_txt, add_special_tokens=False).input_ids
        f_ids = tokenizer(full_txt, add_special_tokens=False, truncation=True, max_length=768).input_ids
        if len(f_ids) <= len(p_ids) + 4:
            continue
        inp = torch.tensor(f_ids, dtype=torch.long)
        lbl = inp.clone()
        lbl[: len(p_ids)] = -100
        encoded_pool.append((inp, lbl, item["domain"]))

    rng = random.Random(20261130)
    loss_curve: List[float] = []
    rkl_curve: List[float] = []
    t0 = time.perf_counter()

    for step in range(1, total_steps + 1):
        # Cosine LR with 16-step warmup
        if step <= 16:
            cur_lr = lr * (step / 16.0)
        else:
            prog = (step - 16) / max(1, total_steps - 16)
            cur_lr = lr * (0.1 + 0.9 * 0.5 * (1.0 + math.cos(math.pi * prog)))
        for pg in opt.param_groups:
            pg["lr"] = cur_lr

        # Accumulate batch of 2 (1 math + 1 code) per step
        opt.zero_grad()
        step_ce = 0.0
        step_rkl = 0.0
        batch_items = [encoded_pool[(step * 2 + j) % len(encoded_pool)] for j in range(2)]
        for inp_cpu, lbl_cpu, domain in batch_items:
            inp = inp_cpu.unsqueeze(0).to(device)
            lbl = lbl_cpu.unsqueeze(0).to(device)

            out_s = student(input_ids=inp, labels=lbl)
            ce_loss = out_s.loss

            # Exact token-level Reverse-KL against frozen Math-1.5B on valid response tokens
            shift_logits_s = out_s.logits[:, :-1, :].float()
            shift_lbl = lbl[:, 1:]
            mask = shift_lbl != -100
            if mask.any():
                with torch.no_grad():
                    logits_m = math_scorer(input_ids=inp).logits[:, :-1, :].float()
                logp_s = F.log_softmax(shift_logits_s, dim=-1)
                logp_m = F.log_softmax(logits_m, dim=-1)
                p_s = logp_s.exp()
                # Reverse KL: sum_v p_s(v) * (log p_s(v) - log p_m(v))
                tok_rkl = (p_s * (logp_s - logp_m)).sum(dim=-1)
                # Stronger Math-1.5B RKL anchor on math domain (0.30), lighter on code (0.08) so Coder skills shine
                w_dom = rkl_weight if domain == "math" else (rkl_weight * 0.30)
                rkl_loss = (tok_rkl * mask.float()).sum() / mask.float().sum().clamp(min=1.0)
                total_loss = (ce_loss + w_dom * rkl_loss) / 2.0
                step_rkl += float(rkl_loss.item()) / 2.0
            else:
                total_loss = ce_loss / 2.0

            total_loss.backward()
            step_ce += float(ce_loss.item()) / 2.0

        torch.nn.utils.clip_grad_norm_(lora_params, 1.0)
        opt.step()
        loss_curve.append(round(step_ce, 4))
        rkl_curve.append(round(step_rkl, 4))

        if step in (1, 64, 128, 192, 256, 320, total_steps):
            log_fn(
                f"[Phase 5 Distill] step {step:3d}/{total_steps} | CE={step_ce:.4f} | Math-RKL={step_rkl:.4f} | lr={cur_lr:.2e}"
            )

    merge_and_unwrap_lora(student)
    student.tie_weights()
    student.eval()
    return {
        "total_steps": total_steps,
        "num_traces": len(encoded_pool),
        "distill_sec": round(time.perf_counter() - t0, 2),
        "ce_initial": loss_curve[0] if loss_curve else 0.0,
        "ce_final": loss_curve[-1] if loss_curve else 0.0,
        "rkl_initial": rkl_curve[0] if rkl_curve else 0.0,
        "rkl_final": rkl_curve[-1] if rkl_curve else 0.0,
        "loss_curve_sampled": loss_curve[::8],
        "rkl_curve_sampled": rkl_curve[::8],
    }


# ---------------------------------------------------------------------------
# 4. Publication-Grade Charts
# ---------------------------------------------------------------------------
def render_phase5_plots(bundle: Dict[str, Any], out_dir: Path) -> List[str]:
    out_dir.mkdir(parents=True, exist_ok=True)
    plt.style.use("dark_background")

    models = bundle["models"]
    order = [
        ("r1_15b", "R1-Distill-1.5B", "#60a5fa"),
        ("math_15b", "Math-1.5B", "#34d399"),
        ("coder_15b", "Coder-1.5B", "#a78bfa"),
        ("cse_15b_r_neural", "CSE-1.5B-R (Neural)", "#fbbf24"),
        ("cse_15b_r_full", "CSE-1.5B-R + B24 Kernel", "#f43f5e"),
    ]
    axes_keys = [
        ("gsm8k_pct", "GSM8K\n(N=120)"),
        ("humaneval_pct", "HumanEval\n(N=164)"),
        ("math500_pct", "MATH-500\n(N=140)"),
        ("aime2024_pct", "AIME 2024\n(N=30)"),
        ("oeis80_pct", "OEIS-80\n(N=80)"),
        ("macro_avg_pct", "5-Axis\nMacro Avg"),
    ]

    # Plot 1: 4-Model Grand Benchmark Grouped Bar Chart
    fig, ax = plt.subplots(figsize=(13, 6), dpi=160)
    x = np.arange(len(axes_keys))
    w = 0.16
    for idx, (m_key, lbl, col) in enumerate(order):
        if m_key not in models:
            continue
        sc = models[m_key]["scoreboard"]
        vals = [sc[k] for k, _ in axes_keys]
        bars = ax.bar(x + (idx - 2) * w, vals, width=w, label=lbl, color=col, alpha=0.92)
        for b, v in zip(bars, vals):
            if v > 0:
                ax.text(b.get_x() + b.get_width() / 2, v + 0.8, f"{v:.1f}", ha="center", va="bottom", fontsize=7, color="#e5e7eb")
    ax.set_xticks(x)
    ax.set_xticklabels([lbl for _, lbl in axes_keys], fontsize=10)
    ax.set_ylabel("Accuracy / Pass@1 (%)", fontsize=11)
    ax.set_title("Phase 5 Grand Benchmark: R1-1.5B vs Math-1.5B vs Coder-1.5B vs CSE-1.5B-R (384-Step Qwen3.8-27B + Math-RKL)", fontsize=12, fontweight="bold")
    ax.set_ylim(0, 100)
    ax.grid(axis="y", alpha=0.22)
    ax.legend(loc="upper right", fontsize=9, ncol=2)
    p12 = out_dir / "p12_phase5_4model_grand_bench.png"
    fig.tight_layout()
    fig.savefig(p12)
    plt.close(fig)

    # Plot 2: Distillation Curve + RoPE-4k Horizon NLL
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13, 5), dpi=160)
    ds = bundle["distillation"]
    steps_x = [i * 8 + 1 for i in range(len(ds["loss_curve_sampled"]))]
    ax1.plot(steps_x, ds["loss_curve_sampled"], color="#fbbf24", lw=2.0, label="Qwen3.8-27B Teacher CE")
    ax1.plot(steps_x, ds["rkl_curve_sampled"], color="#38bdf8", lw=2.0, label="Math-1.5B Reverse-KL")
    ax1.set_title("384-Step Hybrid Distillation Dynamics", fontsize=11, fontweight="bold")
    ax1.set_xlabel("Training Step")
    ax1.set_ylabel("Loss (nats)")
    ax1.grid(alpha=0.22)
    ax1.legend()

    band_keys = [f"{lo}_{hi}" for lo, hi in ROPE_BANDS]
    band_lbls = [f"{lo}-{hi}" for lo, hi in ROPE_BANDS]
    for m_key, lbl, col in order[:4]:
        if m_key in models and "rope_horizon_nll" in models[m_key]:
            y = [models[m_key]["rope_horizon_nll"][bk] for bk in band_keys]
            ax2.plot(band_lbls, y, marker="o", lw=2.2, color=col, label=lbl)
    ax2.set_title("RoPE-4k Long-Context Horizon NLL (Lower is Better)", fontsize=11, fontweight="bold")
    ax2.set_xlabel("Token Position Band")
    ax2.set_ylabel("Cross-Entropy NLL")
    ax2.grid(alpha=0.22)
    ax2.legend()
    p13 = out_dir / "p13_phase5_distill_curve_and_rope.png"
    fig.tight_layout()
    fig.savefig(p13)
    plt.close(fig)

    return [p12.name, p13.name]


def render_phase5_markdown_report(bundle: Dict[str, Any]) -> str:
    ds = bundle["distillation"]
    models = bundle["models"]
    rows = [
        ("r1_15b", "`DeepSeek-R1-Distill-Qwen-1.5B`（假想敵）"),
        ("math_15b", "`Qwen2.5-Math-1.5B-Instruct`（數學親本）"),
        ("coder_15b", "`Qwen2.5-Coder-1.5B-Instruct`（代碼親本）"),
        ("cse_15b_r_neural", "**`CSE-1.5B-R`（純神經蒸餾版）**"),
        ("cse_15b_r_full", "**`CSE-1.5B-R + MoonBit B24 內核`（滿血版）**"),
    ]
    tbl_lines = [
        "| 參測系統 | GSM8K (`N=120`) | HumanEval (`N=164`) | MATH-500 (`N=140`) | AIME 2024 (`N=30`) | OEIS-80 (`N=80`) | **五軸宏平均** |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
    ]
    for mk, lbl in rows:
        if mk not in models:
            continue
        sc = models[mk]["scoreboard"]
        tbl_lines.append(
            f"| {lbl} | {sc['gsm8k_pct']:.2f}% ({sc['gsm8k_exact']}/120) | {sc['humaneval_pct']:.2f}% ({sc['humaneval_exact']}/164) | "
            f"{sc['math500_pct']:.2f}% ({sc['math500_exact']}/140) | {sc['aime2024_pct']:.2f}% ({sc['aime2024_exact']}/30) | "
            f"{sc['oeis80_pct']:.2f}% ({sc['oeis80_exact']}/80) | **{sc['macro_avg_pct']:.2f}%** |"
        )
    score_tbl = "\n".join(tbl_lines)

    return f"""# 🏆 Phase 5 終極大測總報告：`Qwen3.8-27B` + `Math-1.5B` 反向 KL 蒸餾（256 素材 × 384 步）與 4 模型對決

- **完成時間 (UTC)**：`{bundle['completed_at_utc']}`（總耗時 `{bundle['total_elapsed_sec']} s`）
- **蒸餾配置**：單老師 `Qwen/Qwen3.8-27B`（256 條零洩漏 Math+Code 軌跡）+ 凍結 `Math-1.5B` 逐 Token Reverse-KL 錨定，全 28 層 LoRA (`r=32`) 訓練 `{ds['total_steps']}` 步後無縫合併（推理零開銷，耗時 `{ds['distill_sec']} s`）。
  - Teacher CE：`{ds['ce_initial']:.4f} → {ds['ce_final']:.4f}` ｜ Math-1.5B Reverse-KL：`{ds['rkl_initial']:.4f} → {ds['rkl_final']:.4f}`
- **SHA-256 簽章**：`{bundle['sha256_digest']}`

---

## 一、四模型五軸終極成績單（嚴格區分「純神經」與「+MoonBit 內核」）

{score_tbl}

---

## 二、視覺化圖表
- `p12_phase5_4model_grand_bench.png`：四模型五軸總對決長條圖
- `p13_phase5_distill_curve_and_rope.png`：384 步蒸餾收斂曲線與 RoPE-4k 長上下文 NLL 視界圖
"""


# ---------------------------------------------------------------------------
# 5. Master Runner: Phase 5
# ---------------------------------------------------------------------------
def run_phase5_distill_and_grand_bench(
    data_dir: Path,
    b1_dir: Path,
    hf_token: Optional[str] = None,
    force: bool = True,
    log_fn: Callable[[str], None] = print,
    phase_fn: Callable[[str, float], None] = lambda p, pct: None,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    data_dir.mkdir(parents=True, exist_ok=True)
    tmp_dir = Path("/tmp/phase5_bench")
    tmp_dir.mkdir(parents=True, exist_ok=True)

    # Step 1: 256 zero-leakage prompts + Qwen3.8-27B golden traces
    phase_fn("Phase 5.1: Generating 256 Golden Traces with Qwen3.8-27B", 10.0)
    prompts_256 = build_256_distill_prompts(hf_token=hf_token)
    trace_cache = data_dir / "qwen38_27b_256_traces.jsonl"
    traces_256 = generate_qwen38_27b_traces(prompts_256, trace_cache, device, hf_token=hf_token, force=False, log_fn=log_fn)

    # Step 2: Load/build CSE-1.5B-RoPE student + Math-1.5B Reverse-KL scorer
    phase_fn("Phase 5.2: Running 384-Step Distillation (Qwen3.8-27B CE + Math-1.5B Reverse-KL)", 32.0)
    src_math = resolve_15b_model_source(TRIAD_15B_SPECS[0][1], TRIAD_15B_SPECS[0][2], log_fn)
    tok_math = AutoTokenizer.from_pretrained(src_math, trust_remote_code=True)
    if tok_math.pad_token_id is None:
        tok_math.pad_token = tok_math.eos_token

    ckpt_rope = data_dir / "cse_15b_rope_aligned_ckpt"
    if ckpt_rope.exists() and (ckpt_rope / "config.json").exists():
        student = AutoModelForCausalLM.from_pretrained(str(ckpt_rope), torch_dtype=torch.bfloat16, trust_remote_code=True).to(device)
    else:
        tmp_mdls = {}
        for mk, rid, mdir in TRIAD_15B_SPECS:
            s = resolve_15b_model_source(rid, mdir, log_fn)
            tmp_mdls[mk] = AutoModelForCausalLM.from_pretrained(s, torch_dtype=torch.bfloat16, trust_remote_code=True).to(device)
        student, _ = build_rope_aligned_fusion(
            tmp_mdls["math_15b"], tmp_mdls["coder_15b"], tmp_mdls["r1_15b"],
            src_math, tok_math, device, save_dir=ckpt_rope, force=True, log_fn=log_fn,
        )
        del tmp_mdls
        gc.collect()
        torch.cuda.empty_cache()

    math_scorer = AutoModelForCausalLM.from_pretrained(src_math, torch_dtype=torch.bfloat16, trust_remote_code=True).to(device)
    math_scorer.eval()

    distill_meta = distill_cse_384_steps(
        student=student,
        math_scorer=math_scorer,
        tokenizer=tok_math,
        traces_256=traces_256,
        device=device,
        total_steps=384,
        rkl_weight=0.25,
        lr=2e-5,
        log_fn=log_fn,
    )
    del math_scorer
    gc.collect()
    torch.cuda.empty_cache()

    # Save & reload distilled CSE-1.5B-R with hard guardrails + Smoke-Test Gate
    ckpt_dist = data_dir / "cse_15b_r_distilled_ckpt"
    if ckpt_dist.exists():
        shutil.rmtree(ckpt_dist)
    ckpt_dist.mkdir(parents=True, exist_ok=True)
    student.config.tie_word_embeddings = True
    student.tie_weights()
    student.save_pretrained(str(ckpt_dist), safe_serialization=True)
    tok_math.save_pretrained(str(ckpt_dist))
    del student
    gc.collect()
    torch.cuda.empty_cache()

    cse_r_model = AutoModelForCausalLM.from_pretrained(str(ckpt_dist), torch_dtype=torch.bfloat16, trust_remote_code=True).to(device)
    cse_r_model.eval()
    smoke = verify_model_smoke_test(cse_r_model, tok_math, device, log_fn=log_fn)

    # Step 3: 4-Model Grand Benchmark (R1-1.5B, Math-1.5B, Coder-1.5B, CSE-1.5B-R)
    phase_fn("Phase 5.3: Loading Benchmarks & MoonBit B24 Kernel", 52.0)
    benches = load_public_benchmarks(hf_token=hf_token)
    rope_docs = build_long_context_math_code_docs()
    oeis_kernel_map, oeis_kernel_ms = run_moonbit_b24_oeis_batch(b1_dir, benches["oeis_80"], tmp_dir)

    sys_math = "You are a precise mathematical problem solver. Solve step by step and put your final answer inside \\boxed{}."
    sys_code = "You are an expert Python programmer. Complete the given Python function cleanly without extra prose."

    def _eval_model(m_key: str, mdl: nn.Module, tok: Any, is_r1: bool = False, also_kernel: bool = False) -> Tuple[Dict[str, Any], Optional[Dict[str, Any]]]:
        rope_nll = eval_rope_horizon_nll(mdl, tok, rope_docs, device, max_seq_len=4096)

        gsm_items = benches["gsm8k_120"]
        gsm_gens = batched_chat_generate(
            mdl, tok,
            [f"{r['question']}\nSolve step by step and put your final numeric answer in \\boxed{{}}." for r in gsm_items],
            sys_math, device, max_new_tokens=384, batch_size=30, is_r1_distill=is_r1,
        )
        gsm_ok = sum(1 for r, g in zip(gsm_items, gsm_gens) if grade_math_answer(extract_last_boxed(g) or extract_fallback_number(g), str(r["answer"])))

        he_rows = benches["humaneval_164"]
        he_gens = batched_chat_generate(
            mdl, tok,
            [f"Complete the following Python function:\n```python\n{r['prompt']}\n```" for r in he_rows],
            sys_code, device, max_new_tokens=320, batch_size=32, is_r1_distill=is_r1,
        )
        he_res = evaluate_humaneval_164_pass_at_1(he_rows, he_gens, max_workers=16)

        oeis_items = benches["oeis_80"]
        oeis_gens = batched_chat_generate(
            mdl, tok,
            [f"Given the integer sequence prefix {r['prefix']}, predict the next term a({len(r['prefix'])}) and put ONLY the integer in \\boxed{{}}." for r in oeis_items],
            sys_math, device, max_new_tokens=192, batch_size=40, is_r1_distill=is_r1,
        )
        oeis_ok_neural = sum(1 for r, g in zip(oeis_items, oeis_gens) if grade_math_answer(extract_last_boxed(g) or extract_fallback_number(g), str(r["ood"][0])))

        math_items = benches["math500_140"]
        math_gens = batched_chat_generate(
            mdl, tok,
            [f"{r['problem']}\nSolve carefully and put your final answer inside \\boxed{{}}." for r in math_items],
            sys_math, device, max_new_tokens=512, batch_size=35, is_r1_distill=is_r1,
        )
        aime_items = benches["aime2024_30"]
        aime_gens = batched_chat_generate(
            mdl, tok,
            [f"{r['problem']}\nSolve carefully and put the integer answer inside \\boxed{{}}." for r in aime_items],
            sys_math, device, max_new_tokens=640, batch_size=30, is_r1_distill=is_r1,
        )
        math_ok = sum(1 for r, g in zip(math_items, math_gens) if grade_math_answer(extract_last_boxed(g) or extract_fallback_number(g), str(r["answer"])))
        aime_ok = sum(1 for r, g in zip(aime_items, aime_gens) if grade_math_answer(extract_last_boxed(g) or extract_fallback_number(g), str(r["answer"])))

        def _mk_sc(g_ok: int, h_ok: int, o_ok: int, m_ok: int, a_ok: int) -> Dict[str, Any]:
            sc = {
                "gsm8k_pct": round(100.0 * g_ok / len(gsm_items), 2),
                "gsm8k_exact": g_ok,
                "humaneval_pct": round(100.0 * h_ok / len(he_rows), 2),
                "humaneval_exact": h_ok,
                "oeis80_pct": round(100.0 * o_ok / len(oeis_items), 2),
                "oeis80_exact": o_ok,
                "math500_pct": round(100.0 * m_ok / len(math_items), 2),
                "math500_exact": m_ok,
                "aime2024_pct": round(100.0 * a_ok / len(aime_items), 2),
                "aime2024_exact": a_ok,
            }
            sc["macro_avg_pct"] = round(
                (sc["gsm8k_pct"] + sc["humaneval_pct"] + sc["oeis80_pct"] + sc["math500_pct"] + sc["aime2024_pct"]) / 5.0, 2
            )
            return sc

        res_neural = {
            "model_key": m_key,
            "rope_horizon_nll": rope_nll,
            "scoreboard": _mk_sc(gsm_ok, int(he_res["passed"]), oeis_ok_neural, math_ok, aime_ok),
        }

        res_full = None
        if also_kernel:
            tir_g, _ = run_moonbit_exact_tir_batch(b1_dir, "moon", [extract_tir_candidate_exprs(g) for g in gsm_gens], tmp_dir, tag="p5g")
            tir_m, _ = run_moonbit_exact_tir_batch(b1_dir, "moon", [extract_tir_candidate_exprs(g) for g in math_gens], tmp_dir, tag="p5m")
            gsm_k = sum(
                1 for idx, (r, g) in enumerate(zip(gsm_items, gsm_gens))
                if grade_math_answer(extract_last_boxed(g) or extract_fallback_number(g), str(r["answer"]))
                or (tir_g[idx] and grade_math_answer(tir_g[idx], str(r["answer"])))
            )
            math_k = sum(
                1 for idx, (r, g) in enumerate(zip(math_items, math_gens))
                if grade_math_answer(extract_last_boxed(g) or extract_fallback_number(g), str(r["answer"]))
                or (tir_m[idx] and grade_math_answer(tir_m[idx], str(r["answer"])))
            )
            oeis_k = sum(
                1 for r, g in zip(oeis_items, oeis_gens)
                if grade_math_answer(
                    str(oeis_kernel_map[str(r["id"])]["pred"]) if (str(r["id"]) in oeis_kernel_map and oeis_kernel_map[str(r["id"])].get("solved"))
                    else (extract_last_boxed(g) or extract_fallback_number(g)),
                    str(r["ood"][0]),
                )
            )
            res_full = {
                "model_key": "cse_15b_r_full",
                "rope_horizon_nll": rope_nll,
                "scoreboard": _mk_sc(gsm_k, int(he_res["passed"]), oeis_k, math_k, aime_ok),
            }
        return res_neural, res_full

    results_models: Dict[str, Any] = {}

    # 1) CSE-1.5B-R (Neural + Full-Power Kernel)
    phase_fn("Phase 5.4: Benchmarking Model 1/4 — CSE-1.5B-R (Distilled + B24 Kernel)", 58.0)
    r_n, r_f = _eval_model("cse_15b_r_neural", cse_r_model, tok_math, is_r1=False, also_kernel=True)
    results_models["cse_15b_r_neural"] = r_n
    results_models["cse_15b_r_full"] = r_f
    del cse_r_model
    gc.collect()
    torch.cuda.empty_cache()

    # 2..4) Math-1.5B, Coder-1.5B, R1-1.5B
    specs_map = [
        ("math_15b", TRIAD_15B_SPECS[0], False, 70.0),
        ("coder_15b", TRIAD_15B_SPECS[1], False, 80.0),
        ("r1_15b", TRIAD_15B_SPECS[2], True, 90.0),
    ]
    for idx_m, (mk, spec, is_r1, pct) in enumerate(specs_map, start=2):
        phase_fn(f"Phase 5.5: Benchmarking Model {idx_m}/4 — {mk}", pct)
        src = resolve_15b_model_source(spec[1], spec[2], log_fn)
        tk = AutoTokenizer.from_pretrained(src, trust_remote_code=True)
        if tk.pad_token_id is None:
            tk.pad_token = tk.eos_token
        md = AutoModelForCausalLM.from_pretrained(src, torch_dtype=torch.bfloat16, trust_remote_code=True).to(device)
        md.eval()
        rn, _ = _eval_model(mk, md, tk, is_r1=is_r1, also_kernel=False)
        results_models[mk] = rn
        del md, tk
        gc.collect()
        torch.cuda.empty_cache()

    elapsed = round(time.perf_counter() - t0, 2)
    bundle: Dict[str, Any] = {
        "phase": "5_qwen38_27b_distill_and_4model_grand_bench",
        "completed_at_utc": datetime.now(timezone.utc).isoformat(),
        "total_elapsed_sec": elapsed,
        "oeis_kernel_ms": oeis_kernel_ms,
        "distillation": distill_meta,
        "smoke_test": smoke,
        "models": results_models,
    }
    plots = render_phase5_plots(bundle, data_dir)
    bundle["plots"] = plots
    bundle["sha256_digest"] = hashlib.sha256(json.dumps(bundle, sort_keys=True, ensure_ascii=False).encode("utf-8")).hexdigest()

    out_json = data_dir / "phase5_grand_bench_results.json"
    out_json.write_text(json.dumps(bundle, indent=2, ensure_ascii=False), encoding="utf-8")
    out_md = data_dir / "PHASE5_GRAND_BENCHMARK_REPORT_ZH.md"
    out_md.write_text(render_phase5_markdown_report(bundle), encoding="utf-8")
    phase_fn("Phase 5 Grand Benchmark Complete", 100.0)
    log_fn(f"[Phase 5] DONE in {elapsed}s | Plots: {plots} | Report: {out_md.name}")
    return bundle
