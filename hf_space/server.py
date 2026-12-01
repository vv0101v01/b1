#!/usr/bin/env python3
"""
server.py — CSE-Mahlo Live FastAPI + Gradio Research Console & Autonomous Daemon
================================================================================
Serves both:
  - Phase 1 (Batch 22): 3×7.6B Non-Abelian Sheaf Cohomology + CUDA Sheaf-Hodge + UMahloSub Society
  - Phase 2 (Batch 23): <2B Triad (Math-1.5B × Coder-1.5B × R1-1.5B) Wreath/Block-Sinkhorn
                        Permutation-Layer Fusion + Tucker Tree-Tensor Operator Network +
                        3-Stage MoonBit Zero-Float `dAST` Kernel & Self-Distillation Loop
"""

from __future__ import annotations

import json
import os
import threading
from pathlib import Path
from typing import Any, Dict, Optional, Tuple

import gradio as gr
import uvicorn
from fastapi import FastAPI
from fastapi.responses import FileResponse, JSONResponse

import campaign_engine as ce

app = FastAPI(
    title="CSE-Mahlo Autonomous GPU & MoonBit Kernel Laboratory",
    version="23.0.0",
)


def _start_bg_campaign(
    force: bool = False,
    phase2_only: bool = False,
    phase3_only: bool = False,
    phase4a_only: bool = False,
    phase4b_only: bool = False,
    phase5_only: bool = False,
) -> bool:
    snap = ce.STATE.snapshot()
    if snap["running"]:
        return False
    if phase5_only:
        target_fn = ce.execute_phase5_campaign
    elif phase4b_only:
        target_fn = ce.execute_phase4b_campaign
    elif phase4a_only:
        target_fn = ce.execute_phase4a_campaign
    elif phase3_only:
        target_fn = ce.execute_phase3_campaign
    elif phase2_only:
        target_fn = ce.execute_phase2_campaign
    else:
        target_fn = ce.execute_full_campaign
    t = threading.Thread(target=target_fn, kwargs={"force": force}, daemon=True)
    t.start()
    return True


@app.on_event("startup")
def _on_startup() -> None:
    ce.STATE.log("CSE-Mahlo v23.3 FastAPI + Gradio server booted on 0.0.0.0:7860.")
    _start_bg_campaign(force=False, phase2_only=False, phase3_only=False)


@app.get("/api/health")
def api_health() -> Dict[str, Any]:
    return {"ok": True, "hardware": ce.detect_hardware_info(), "state": ce.STATE.snapshot()}


@app.get("/api/status")
def api_status() -> Dict[str, Any]:
    res_p1 = ce.DATA_DIR / "campaign_results.json"
    res_p2 = ce.DATA_DIR / "phase2_tensor_ast_results.json"
    res_p3 = ce.DATA_DIR / "phase3_capability_matrix_results.json"
    summary_p1 = None
    summary_p2 = None
    summary_p3 = None

    if res_p1.exists():
        try:
            d = json.loads(res_p1.read_text(encoding="utf-8"))
            summary_p1 = {
                "completed_at_utc": d.get("completed_at_utc"),
                "total_elapsed_sec": d.get("total_elapsed_sec"),
                "recorded_device": d.get("hardware", {}).get("device_name"),
                "recorded_vram_gb": d.get("hardware", {}).get("vram_total_gb"),
                "sha256_digest": d.get("sha256_digest"),
                "moonbit_pass": d.get("pillar0_moonbit", {}).get("total_pass_lines"),
            }
        except Exception:
            summary_p1 = None

    if res_p2.exists():
        try:
            d2 = json.loads(res_p2.read_text(encoding="utf-8"))
            ev = d2.get("stage_d_evaluation", {})
            summary_p2 = {
                "completed_at_utc": d2.get("completed_at_utc"),
                "total_elapsed_sec": d2.get("total_elapsed_sec"),
                "recorded_device": d2.get("hardware", {}).get("device_name"),
                "sha256_digest": d2.get("sha256_digest"),
                "moonbit_pass": d2.get("moonbit_b23_gate", {}).get("total_pass_lines"),
                "math_15b_ood_pct": ev.get("math_15b_only", {}).get("ood_accuracy_pct"),
                "round0_ood_pct": ev.get("round0_fused_tucker_dast", {}).get("ood_accuracy_pct"),
                "round1_ood_pct": ev.get("round1_self_distilled_dast", {}).get("ood_accuracy_pct"),
                "probe_nll": d2.get("stage_ab_fusion", {}).get("probe_nll"),
            }
        except Exception:
            summary_p2 = None

    if res_p3.exists():
        try:
            d3 = json.loads(res_p3.read_text(encoding="utf-8"))
            summary_p3 = {
                "completed_at_utc": d3.get("completed_at_utc"),
                "total_elapsed_sec": d3.get("total_elapsed_sec"),
                "recorded_device": d3.get("hardware", {}).get("device_name"),
                "sha256_digest": d3.get("sha256_digest"),
                "scoreboard": d3.get("scoreboard"),
                "tir_bridge_telemetry": d3.get("tir_bridge_telemetry"),
            }
        except Exception:
            summary_p3 = None

    return {
        "live_hardware": ce.detect_hardware_info(),
        "campaign_state": ce.STATE.snapshot(),
        "has_persisted_results": res_p1.exists(),
        "has_phase2_results": res_p2.exists(),
        "has_phase3_results": res_p3.exists(),
        "persisted_summary": summary_p1,
        "phase2_summary": summary_p2,
        "phase3_summary": summary_p3,
    }


@app.get("/api/results")
def api_results() -> JSONResponse:
    res_file = ce.DATA_DIR / "campaign_results.json"
    if not res_file.exists():
        ce.try_restore_from_bucket()
    if not res_file.exists():
        return JSONResponse({"ready": False, "state": ce.STATE.snapshot()}, status_code=202)
    return JSONResponse(json.loads(res_file.read_text(encoding="utf-8")))


@app.get("/api/phase2_results")
def api_phase2_results() -> JSONResponse:
    res_file = ce.DATA_DIR / "phase2_tensor_ast_results.json"
    if not res_file.exists():
        ce.try_restore_from_bucket()
    if not res_file.exists():
        return JSONResponse({"ready": False, "state": ce.STATE.snapshot()}, status_code=202)
    return JSONResponse(json.loads(res_file.read_text(encoding="utf-8")))


@app.get("/api/phase3_results")
def api_phase3_results() -> JSONResponse:
    res_file = ce.DATA_DIR / "phase3_capability_matrix_results.json"
    if not res_file.exists():
        ce.try_restore_from_bucket()
    if not res_file.exists():
        return JSONResponse({"ready": False, "state": ce.STATE.snapshot()}, status_code=202)
    return JSONResponse(json.loads(res_file.read_text(encoding="utf-8")))


@app.get("/api/phase4a_results")
def api_phase4a_results() -> JSONResponse:
    res_file = ce.DATA_DIR / "phase4a_rope_fusion_results.json"
    if not res_file.exists():
        ce.try_restore_from_bucket()
    if not res_file.exists():
        return JSONResponse({"ready": False, "state": ce.STATE.snapshot()}, status_code=202)
    return JSONResponse(json.loads(res_file.read_text(encoding="utf-8")))


@app.get("/api/phase4b_results")
def api_phase4b_results() -> JSONResponse:
    res_file = ce.DATA_DIR / "phase4b_two_model_results.json"
    if not res_file.exists():
        ce.try_restore_from_bucket()
    if not res_file.exists():
        return JSONResponse({"ready": False, "state": ce.STATE.snapshot()}, status_code=202)
    return JSONResponse(json.loads(res_file.read_text(encoding="utf-8")))


@app.get("/api/phase5_results")
def api_phase5_results() -> JSONResponse:
    res_file = ce.DATA_DIR / "phase5_grand_bench_results.json"
    if not res_file.exists():
        ce.try_restore_from_bucket()
    if not res_file.exists():
        return JSONResponse({"ready": False, "state": ce.STATE.snapshot()}, status_code=202)
    return JSONResponse(json.loads(res_file.read_text(encoding="utf-8")))


@app.get("/api/artifact/{filename}")
def api_artifact(filename: str):
    safe_name = Path(filename).name
    target = ce.DATA_DIR / safe_name
    if not target.exists():
        ce.try_restore_from_bucket()
    if not target.exists():
        return JSONResponse({"error": "not_found", "file": safe_name}, status_code=404)
    return FileResponse(str(target))


@app.post("/api/trigger")
def api_trigger(force: bool = True) -> Dict[str, Any]:
    started = _start_bg_campaign(force=force, phase2_only=False)
    return {"started": started, "state": ce.STATE.snapshot()}


@app.post("/api/trigger_phase2")
def api_trigger_phase2(force: bool = True) -> Dict[str, Any]:
    started = _start_bg_campaign(force=force, phase2_only=True)
    return {"started": started, "state": ce.STATE.snapshot()}


@app.post("/api/trigger_phase3")
def api_trigger_phase3(force: bool = True) -> Dict[str, Any]:
    started = _start_bg_campaign(force=force, phase3_only=True)
    return {"started": started, "state": ce.STATE.snapshot()}


@app.post("/api/trigger_phase4a")
def api_trigger_phase4a(force: bool = True) -> Dict[str, Any]:
    started = _start_bg_campaign(force=force, phase4a_only=True)
    return {"started": started, "state": ce.STATE.snapshot()}


@app.post("/api/trigger_phase4b")
def api_trigger_phase4b(force: bool = False) -> Dict[str, Any]:
    started = _start_bg_campaign(force=force, phase4b_only=True)
    return {"started": started, "state": ce.STATE.snapshot()}


@app.post("/api/trigger_phase5")
def api_trigger_phase5(force: bool = True) -> Dict[str, Any]:
    started = _start_bg_campaign(force=force, phase5_only=True)
    return {"started": started, "state": ce.STATE.snapshot()}


# =============================================================================
# Gradio Interactive Research Console (Phase 3 + Phase 2 + Live dAST + Phase 1)
# =============================================================================

def ui_load_dashboard() -> Tuple[
    str,
    str, Optional[str], Optional[str], Optional[str], Optional[str],
    str, Optional[str], Optional[str], Optional[str], Optional[str],
    str, Optional[str], Optional[str], Optional[str], Optional[str],
    str,
]:
    ce.try_restore_from_bucket()
    hw = ce.detect_hardware_info()
    st = ce.STATE.snapshot()
    status_md = (
        f"### 即時容器狀態：`{st['phase']}`（進度 `{st['progress_pct']:.1f}%`）\n"
        f"- **當前掛載硬體**：`{hw['device_name']}`（CUDA=`{hw['cuda_available']}`, VRAM=`{hw['vram_total_gb']} GB`, CC=`{hw['compute_capability']}`）\n"
        f"- **持久化儲存卷**：`{hw['data_dir']}` ⇄ HF Bucket `{ce.BUCKET_ID}`"
    )
    logs_txt = "\n".join(st["recent_logs"][-45:]) or "(No logs yet)"

    p3_md_path = ce.DATA_DIR / "PHASE3_CAPABILITY_BENCHMARK_REPORT_ZH.md"
    p3_report = (
        p3_md_path.read_text(encoding="utf-8")
        if p3_md_path.exists()
        else "⏳ **Phase 3 (全維度能力摸底基測：`GSM8K` + `HumanEval-164` + `RoPE 4k` + `OEIS-80` + `MATH-500` + `AIME 2024`) 正在執行或待啟動**，請點擊上方「重新整理遙測與圖表」查看即時進度！"
    )

    p2_md_path = ce.DATA_DIR / "PHASE2_TENSOR_AST_REPORT_ZH.md"
    p2_report = (
        p2_md_path.read_text(encoding="utf-8")
        if p2_md_path.exists()
        else "⏳ **Phase 2 報告載入中...**"
    )

    p1_md_path = ce.DATA_DIR / "CAMPAIGN_REPORT_ZH.md"
    p1_report = (
        p1_md_path.read_text(encoding="utf-8")
        if p1_md_path.exists()
        else "⏳ **Phase 1 報告載入中...**"
    )

    def _img(name: str) -> Optional[str]:
        p = ce.DATA_DIR / name
        return str(p) if p.exists() else None

    return (
        status_md,
        p3_report,
        _img("p9_capability_radar_and_ladder.png"),
        _img("p10_retention_and_rope_horizon.png"),
        _img("p11_oeis80_operator_gap_matrix.png"),
        _img("p12_math500_aime_failure_taxonomy.png"),
        p2_report,
        _img("p5_wreath_sinkhorn_alignment.png"),
        _img("p6_tucker_mera_training.png"),
        _img("p7_dast_triad_accuracy.png"),
        _img("p8_self_distillation_gain.png"),
        p1_report,
        _img("p1_phase_diagram.png"),
        _img("p2_transformer_cohomology.png"),
        _img("p3_symbolic_grokking.png"),
        _img("p4_mahlo_society.png"),
        logs_txt,
    )


def ui_run_moonbit_gate(mode: str) -> str:
    try:
        if mode == "report23":
            out, ms = ce.run_moon_pkg("cmd/emerg", ["--report23"])
        elif mode == "emerg_full":
            out, ms = ce.run_moon_pkg("cmd/emerg", ["--report", "--report23", "--sweep", "--society"])
        elif mode == "criteria_s1_s5":
            out, ms = ce.run_moon_pkg("cmd/tools", ["synthesize", "--check"])
        elif mode == "specs_i1_i4":
            out, ms = ce.run_moon_pkg("cmd/synth", ["--specs"])
        else:
            out, ms = ce.run_moon_pkg("cmd/tools", ["stats"])
            out2, _ = ce.run_moon_pkg("cmd/tools", ["audit"])
            out3, _ = ce.run_moon_pkg("cmd/tools", ["dups", "--short"])
            out = f"{out}\n{out2}\n{out3}"
        return f"# [MoonBit Native Execution: {ms:.1f} ms]\n{out}"
    except Exception as exc:
        return f"[ERROR] {exc}"


def ui_live_denoise(prefix_csv: str, ood_csv: str, cands_txt: str) -> str:
    try:
        return ce.run_live_dast_sandbox(prefix_csv, ood_csv, cands_txt)
    except Exception as exc:
        return f"[ERROR] {exc}"


def ui_trigger_phase2() -> str:
    started = _start_bg_campaign(force=True, phase2_only=True)
    return "✅ 已啟動背景 Phase 2 (`<2B` 張量算子網 + 置換層融合 + `dAST` 內核)！" if started else "⚠️ 戰役已在執行中，請稍候刷新。"


def ui_trigger_phase3() -> str:
    started = _start_bg_campaign(force=True, phase3_only=True)
    return "✅ 已啟動背景 Phase 3 (全維度能力摸底基測：`GSM8K` + `HumanEval-164` + `OEIS-80` + `MATH-500` + `AIME 2024`)！" if started else "⚠️ 戰役已在執行中，請稍候刷新。"


def ui_switch_hardware(target_hw: str, sleep_sec: int) -> str:
    tok = os.environ.get("HF_TOKEN")
    if not tok:
        return "❌ 容器未注入 HF_TOKEN Secret，無法呼叫 HfApi 切換硬體。"
    try:
        from huggingface_hub import HfApi
        api = HfApi(token=tok)
        if target_hw == "PAUSE":
            rt = api.pause_space(ce.SPACE_REPO_ID)
            return f"⏸️ 已暫停 Space `{ce.SPACE_REPO_ID}`（stage={rt.stage}）。"
        rt = api.request_space_hardware(ce.SPACE_REPO_ID, target_hw, sleep_time=int(sleep_sec))
        return f"🚀 已請求切換硬體至 `{target_hw}`（requested={rt.requested_hardware}, sleep_time={rt.sleep_time}s）！"
    except Exception as exc:
        return f"❌ 切換失敗：{exc}"


def build_gradio_ui() -> gr.Blocks:
    with gr.Blocks(title="CSE-Mahlo · 張量算子網路 × 置換層融合 × 去噪語法樹數學內核實驗室") as demo:
        gr.Markdown(
            "# 🌌 CSE-Mahlo · 層同調相變、`<2B` 花環置換融合與去噪語法樹數學內核實驗室\n"
            "**MoonBit `vv0101v01/b1`（批次 1–23 零浮點形式化驗證，`902 PASS`） × "
            "Phase 2 `<2B` 三角融合（`Math-1.5B × Coder-1.5B × R1-1.5B` 花環積 `S₂≀S₆` + Block-Sinkhorn + Tucker `48³` 張量算子網 + `dAST` 去噪語法樹） × "
            "Phase 1 `3×7.6B` 層霍奇與內部 Mahlo 湧現社會**"
        )

        with gr.Row():
            btn_refresh = gr.Button("🔄 重新整理遙測與圖表 (Refresh Telemetry & Plots)", variant="primary")
            btn_p3 = gr.Button("🎯 重跑 Phase 3 全維度能力摸底基測", variant="secondary")
            btn_p2 = gr.Button("🧬 重跑 Phase 2 `<2B` 張量語法樹融合戰役", variant="secondary")
        rerun_msg = gr.Markdown("")
        status_box = gr.Markdown()

        with gr.Tabs():
            with gr.TabItem("🎯 Phase 3 · 全維度能力摸底基測與失敗模式解剖 (Pure Option A)"):
                p3_report_box = gr.Markdown()
                with gr.Row():
                    img_p9 = gr.Image(label="P9: 5-Axis Capability Radar & 4-Tier Benchmark Ladder", type="filepath")
                    img_p10 = gr.Image(label="P10: RoPE Context Horizon (up to 4,096) & GSM8K / HumanEval Retention", type="filepath")
                with gr.Row():
                    img_p11 = gr.Image(label="P11: OEIS-80 Real-World Sequence Operator Coverage & Gap Matrix", type="filepath")
                    img_p12 = gr.Image(label="P12: MATH-500 7-Subject Breakdown & 6-Bucket Failure-Mode Taxonomy", type="filepath")

            with gr.TabItem("🧬 Phase 2 · `<2B` 張量算子網路 × 置換層融合 × `dAST` 內核 (Batch 23)"):
                p2_report_box = gr.Markdown()
                with gr.Row():
                    img_p5 = gr.Image(label="P5: 28-Layer GQA Wreath (S₂≀S₆) & Differentiable Block-Sinkhorn Curl Flow", type="filepath")
                    img_p6 = gr.Image(label="P6: Tucker (48×48×48) + MERA Stiefel Isometry Training & 8,960-Ch Gain", type="filepath")
                with gr.Row():
                    img_p7 = gr.Image(label="P7: 60-Task Held-Out OOD Exact Accuracy Ladder (Zero-Float MoonBit b23 Verified)", type="filepath")
                    img_p8 = gr.Image(label="P8: Per-Family Breakdown & Kernel-Certified LoRA Self-Distillation Curve", type="filepath")

            with gr.TabItem("🛡️ 即時 `dAST` 去噪語法樹 × MoonBit 零浮點內核互動沙盒"):
                gr.Markdown(
                    "直接輸入 `<2B` 模型產生的含噪表達式（可含反引號、失衡括號、`.0`、`+0`、跨分支常數衝突或顯式型別洞 `?c0, ?c1`），"
                    "即時呼叫原生 MoonBit `foundation/b23` 執行 **Stage-1 清洗 → Stage-2 Belnap `B₄` 挖洞與 `@core.Rat` 精確反解 → Stage-3 OOD 整數驗證**："
                )
                with gr.Row():
                    inp_pref = gr.Textbox(value="-14, -11, -5, 7, 31", label="觀測前綴 Prefix (k = 0..4)")
                    inp_ood = gr.Textbox(value="79, 175, 367", label="視界外真值 Held-Out OOD (k = 5..7)")
                inp_cands = gr.Textbox(
                    value="`a_k = ((3 * 2^(k + 0) * 1) - 1.0 + (k - k)))`\n2 * (2**k) - 1\n3 * (2**k) + 5",
                    lines=4,
                    label="含噪候選表達式列表（每行一條，模擬多顆 <2B 分支輸出）",
                )
                btn_denoise = gr.Button("⚡ 呼叫原生 MoonBit `b23` 內核去噪與反解", variant="primary")
                denoise_out = gr.Code(label="MoonBit Zero-Float dAST Kernel JSON Output", language="json", lines=16)
                btn_denoise.click(fn=ui_live_denoise, inputs=[inp_pref, inp_ood, inp_cands], outputs=[denoise_out])

            with gr.TabItem("📊 Phase 1 · `3×7.6B` 五柱層同調與湧現社會總報告 (Batch 22)"):
                p1_report_box = gr.Markdown()
                with gr.Row():
                    img_p1 = gr.Image(label="Pillar 1: CUDA Sheaf-Hodge & Red Queen Curl Tax (α_c = 1/3)", type="filepath")
                    img_p2 = gr.Image(label="Pillar 2: 3×7.6B 28-Layer Non-Abelian Cohomology & Cone Surgery", type="filepath")
                with gr.Row():
                    img_p3 = gr.Image(label="Pillar 3: Collective Symbolic Grokking Curve (Qwen2.5-Math × E-Graph OCF)", type="filepath")
                    img_p4 = gr.Image(label="Pillar 4: 12-Gen Topological MAP-Elites & UMahloSub(f) Climb", type="filepath")

            with gr.TabItem("🧮 Pillar 0 · 即時 MoonBit 形式化驗證器 (`B1–B23`, `902 PASS`)"):
                with gr.Row():
                    mb_mode = gr.Dropdown(
                        choices=[
                            ("Batch 23 張量網路＋花環置換層＋dAST 完整報告 (`cmd/emerg --report23`)", "report23"),
                            ("Batch 22+23 雙報告＋四軸相變掃描＋四世代社會 (`cmd/emerg`)", "emerg_full"),
                            ("全倉 31 套件行數＋零死碼＋≥25字元零重複稽核 (`cmd/tools`)", "debt_audit"),
                            ("合成拓撲守門 S1–S5 (`cmd/tools synthesize --check`)", "criteria_s1_s5"),
                            ("無損邊界規格 I1–I4 (`cmd/synth --specs`)", "specs_i1_i4"),
                        ],
                        value="report23",
                        label="選擇形式化驗證項目",
                    )
                    btn_mb = gr.Button("▶️ 立即執行 MoonBit 原生驗證", variant="primary")
                mb_out = gr.Code(label="MoonBit Native Verifier Output", language=None, lines=24)
                btn_mb.click(fn=ui_run_moonbit_gate, inputs=[mb_mode], outputs=[mb_out])

            with gr.TabItem("🎛️ 自主硬體調度與日誌台 (Hardware Switcher & Live Logs)"):
                with gr.Row():
                    hw_sel = gr.Dropdown(
                        choices=["cpu-basic", "l4x1", "l40sx1", "a100-large", "rtx-pro-6000", "PAUSE"],
                        value="cpu-basic",
                        label="目標硬體規格",
                    )
                    sleep_slider = gr.Slider(minimum=300, maximum=7200, step=300, value=1800, label="自動休眠保護 (秒)")
                    btn_hw = gr.Button("🚀 執行硬體切換", variant="stop")
                hw_out = gr.Markdown()
                btn_hw.click(fn=ui_switch_hardware, inputs=[hw_sel, sleep_slider], outputs=[hw_out])
                logs_box = gr.Code(label="即時背景戰役日誌 (UTC)", language=None, lines=20)

        outputs_all = [
            status_box,
            p3_report_box, img_p9, img_p10, img_p11, img_p12,
            p2_report_box, img_p5, img_p6, img_p7, img_p8,
            p1_report_box, img_p1, img_p2, img_p3, img_p4,
            logs_box,
        ]
        btn_refresh.click(fn=ui_load_dashboard, inputs=[], outputs=outputs_all)
        btn_p3.click(fn=ui_trigger_phase3, inputs=[], outputs=[rerun_msg])
        btn_p2.click(fn=ui_trigger_phase2, inputs=[], outputs=[rerun_msg])
        demo.load(fn=ui_load_dashboard, inputs=[], outputs=outputs_all)

    return demo


gradio_app = build_gradio_ui()
app = gr.mount_gradio_app(app, gradio_app, path="/")


if __name__ == "__main__":
    port = int(os.environ.get("PORT", "7860"))
    uvicorn.run(app, host="0.0.0.0", port=port, log_level="info")
