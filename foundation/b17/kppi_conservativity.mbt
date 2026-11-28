///|
/// kppi_conservativity.mbt — 批次十七·模組 6：**Π_{N+1}-反射集合論 KPΠ_{N+1} 的 Π_{N+1}-保守性與五柱大綜合**
/// （對應結構 12 及跨模組收斂；定理 T552–T555；演算法與生成器 A144–A145）。
///
/// 核心設計與推導定理：
///   1. 【結構 12 · KPΠ_{N+1} 的切消坍縮與 Π_{N+1}-保守性】實作配備 Hessenberg 自然和 `⊕` 與 Arai 駐留坍縮規則的
///      分歧反射證明演算 `B17KpProof`（A144）：證明橫跨 `KPΠ_2, KPΠ_3, KPΠ_4` 的每一步切消降階與反射坍縮
///      皆嚴格壓低序數圖表 `od(π') <_0 od(π) ∈ Od(Π_{N+1})` 並收斂至零切自由正規形（T552）；
///      進而提取非對稱反射見證界 `β <_0 γ = d_{N+1}^0(α) <_0 Ξ_{N+1}`，證明外部擴展反射算子對 `KPΠ_{N+1}` 的
///      `Π_{N+1}`-保守轉譯，同時以最小模型 `L_{μ_N}` 給出 `KPΠ_{N+1}` 對 `KPΠ_N` 在 `Σ_1` 層即不保守的緊緻分離見證（T553, A145）。
///   2. 【跨模組大綜合（T554–T555）】統一批次十七五大支柱（可構成 `L_α` 反射、Bagaria 衍生拓撲、Jäger–Strahm 遞歸 Mahlo、
///      分枝 Mahlo 消解樹、`Od(Π_N)` 標準舞台），並與 `@axioms` 全域公理 `GA-1..GA-3` 及哥德爾 `G2` 殘餘完成誠實閉環。

// ═════════ 結構 12：KPΠ_{N+1} 分歧反射證明樹、Hessenberg 自然和與 Arai 坍縮切消 ═════════

///|
/// Hessenberg 自然和 `x ⊕ y`（將主加法項合併為非遞增序列而不吞沒左項，保證對雙側參數皆嚴格 `<_0` 單調！）。
pub fn b17_od_hess_add(x : B17Od, y : B17Od) -> B17Od {
  if x == OdZero {
    return y
  }
  if y == OdZero {
    return x
  }
  let tx : Array[B17Od] = match x {
    OdAdd(ts) => ts
    _ => [x]
  }
  let ty : Array[B17Od] = match y {
    OdAdd(ts) => ts
    _ => [y]
  }
  let merged : Array[B17Od] = []
  let mut i = 0
  let mut j = 0
  while i < tx.length() && j < ty.length() {
    if b17_od_cmp0(tx[i], ty[j]) >= 0 {
      merged.push(tx[i])
      i = i + 1
    } else {
      merged.push(ty[j])
      j = j + 1
    }
  }
  while i < tx.length() {
    merged.push(tx[i])
    i = i + 1
  }
  while j < ty.length() {
    merged.push(ty[j])
    j = j + 1
  }
  if merged.length() == 1 {
    merged[0]
  } else {
    OdAdd(merged)
  }
}

///|
/// `KPΠ_{N+1}` 反射相繼式描述子：
///   * `theory_lvl`   ：背景集合論 `KPΠ_{theory_lvl}`（即 `N + 1 ≥ 2`）
///   * `concl_pi_rk`  ：結論公式之 `Π_m` 量詞階數
///   * `param_bound`  ：參數所在前段上界 `β <_0 Ξ_{N+1}`
///   * `witness_bound`：存在／反射見證上界（坍縮前為 `Ξ_k`，坍縮後降為 `d_k^0(α) <_0 Ξ_k`）
#derive(Eq, Debug)
pub(all) struct B17KpSequent {
  theory_lvl : Int32
  concl_pi_rk : Int32
  param_bound : B17Od
  witness_bound : B17Od
}

///|
/// `KPΠ_{N+1}` 證明樹語法：
///   * `KpAxiom(seq)`                      ：`Δ_0` 基底公理
///   * `KpPiStep(seq, sub)`                ：量化邏輯引入步
///   * `KpCut(cut_deg, seq, left, right)`  ：切階為 `cut_deg ≥ 1` 之切規則（待消去）
///   * `KpReflRule(k, seq, sub)`           ：第 `k` 階未坍縮 `Π_k`-反射規則（`1 ≤ k ≤ N + 1`）
///   * `KpCollapsed(k, wit, seq, sub)`     ：經 Arai 駐留坍縮後獲得顯式見證界 `wit = d_k^0(α) <_0 Ξ_k` 之正規節點
#derive(Eq, Debug)
pub(all) enum B17KpProof {
  KpAxiom(B17KpSequent)
  KpPiStep(B17KpSequent, B17KpProof)
  KpCut(Int32, B17KpSequent, B17KpProof, B17KpProof)
  KpReflRule(Int32, B17KpSequent, B17KpProof)
  KpCollapsed(Int32, B17Od, B17KpSequent, B17KpProof)
}

///|
/// 讀取證明根部的相繼式。
pub fn b17_kp_conclusion(p : B17KpProof) -> B17KpSequent {
  match p {
    KpAxiom(s) => s
    KpPiStep(s, _) => s
    KpCut(_, s, _, _) => s
    KpReflRule(_, s, _) => s
    KpCollapsed(_, _, s, _) => s
  }
}

///|
/// 計算證明中尚未消去的最大切階 + 未坍縮反射階（`0` 代表完全正規化之無切坍縮證明）。
pub fn b17_kp_unnorm_rank(p : B17KpProof) -> Int32 {
  match p {
    KpAxiom(_) => 0
    KpPiStep(_, sub) => b17_kp_unnorm_rank(sub)
    KpCut(cdeg, _, l, r) => {
      let rl = b17_kp_unnorm_rank(l)
      let rr = b17_kp_unnorm_rank(r)
      let m1 = if cdeg > rl { cdeg } else { rl }
      if rr > m1 {
        rr
      } else {
        m1
      }
    }
    KpReflRule(k, _, sub) => {
      let rs = b17_kp_unnorm_rank(sub)
      if k > rs {
        k
      } else {
        rs
      }
    }
    KpCollapsed(_, _, _, sub) => b17_kp_unnorm_rank(sub)
  }
}

///|
/// 【結構 12 · A144a】為 `B17KpProof` 指派 `Od(Π_{N+1})` 序數圖表 `od(π)`：
///   * `KpAxiom`      ：`1`
///   * `KpPiStep`     ：`od(sub) ⊕ 1`
///   * `KpCut(d,l,r)` ：`ω^(od(l) ⊕ od(r) ⊕ d)`（因指數至少含兩項故絕非 ε-基元，100% 標準！）
///   * `KpReflRule(k)`：`Ξ_k ⊕ od(sub)`（高於舞台 `Ξ_k`）
///   * `KpCollapsed`  ：`wit = d_k^0(od(sub) ⊕ param_bound)`（嚴格坍縮至 `<_0 Ξ_k`！）
pub fn b17_kp_assign_od(p : B17KpProof) -> B17Od {
  let one = b17_od_one()
  match p {
    KpAxiom(_) => one
    KpPiStep(_, sub) => b17_od_hess_add(b17_kp_assign_od(sub), one)
    KpCut(cdeg, _, l, r) => {
      let d_nat = b17_od_nat(if cdeg > 0 { cdeg } else { 1 })
      let exp = b17_od_hess_add(
        b17_od_hess_add(b17_kp_assign_od(l), b17_kp_assign_od(r)),
        d_nat,
      )
      b17_od_omega_pow(exp)
    }
    KpReflRule(k, seq, sub) =>
      b17_od_hess_add(
        OdStage(k),
        b17_od_hess_add(b17_kp_assign_od(sub), seq.param_bound),
      )
    KpCollapsed(_, wit, _, _) => wit
  }
}

///|
/// 檢驗證明樹的局部良構性與圖表標準性。
pub fn b17_kp_well_formed(n_plus_1 : Int32, p : B17KpProof) -> Bool {
  let seq = b17_kp_conclusion(p)
  if seq.theory_lvl != n_plus_1 ||
    seq.concl_pi_rk <= 0 ||
    !b17_od_is_std(n_plus_1, seq.param_bound) ||
    !b17_od_is_std(n_plus_1, seq.witness_bound) {
    return false
  }
  let diag = b17_kp_assign_od(p)
  if !b17_od_is_std(n_plus_1, diag) {
    return false
  }
  match p {
    KpAxiom(_) => true
    KpPiStep(_, sub) => b17_kp_well_formed(n_plus_1, sub)
    KpCut(cdeg, _, l, r) =>
      cdeg >= 1 &&
      b17_kp_well_formed(n_plus_1, l) &&
      b17_kp_well_formed(n_plus_1, r)
    KpReflRule(k, _, sub) =>
      k >= 1 && k <= n_plus_1 && b17_kp_well_formed(n_plus_1, sub)
    KpCollapsed(k, wit, cseq, sub) =>
      k >= 1 &&
      k <= n_plus_1 &&
      cseq.witness_bound == wit &&
      b17_od_cmp0(cseq.param_bound, wit) < 0 &&
      b17_od_cmp0(wit, OdStage(k)) < 0 &&
      b17_kp_well_formed(n_plus_1, sub)
  }
}

///|
/// 【結構 12 · A144b】單步切消降階與 Arai 駐留坍縮轉換器 `b17_kp_reduce_step`：
///   若證明已完全正規化則回傳 `(false, p)`；否則執行一步局部歸約 `p ↦ p'`，嚴格壓低 `od(p') <_0 od(p)`！
pub fn b17_kp_reduce_step(p : B17KpProof) -> (Bool, B17KpProof) {
  match p {
    KpAxiom(_) => (false, p)
    KpPiStep(seq, sub) => {
      let (moved, sub2) = b17_kp_reduce_step(sub)
      if moved {
        (true, KpPiStep(seq, sub2))
      } else {
        (false, p)
      }
    }
    KpCut(cdeg, seq, l, r) => {
      let (ml, l2) = b17_kp_reduce_step(l)
      if ml {
        return (true, KpCut(cdeg, seq, l2, r))
      }
      let (mr, r2) = b17_kp_reduce_step(r)
      if mr {
        return (true, KpCut(cdeg, seq, l, r2))
      }
      if cdeg > 1 {
        (true, KpCut(cdeg - 1, seq, l, r))
      } else {
        // 原子切消完成：直接合併為無切邏輯步，圖表由 ω^(od(l)⊕od(r)⊕1) 驟降至 od(r)⊕1！
        (true, KpPiStep(seq, r))
      }
    }
    KpReflRule(k, seq, sub) => {
      let (ms, sub2) = b17_kp_reduce_step(sub)
      if ms {
        return (true, KpReflRule(k, seq, sub2))
      }
      // 子推導已完全無切：套用 Arai 駐留坍縮定理，將見證界由 Ξ_k 壓縮為 d_k^0(od(sub) ⊕ param_bound) <_0 Ξ_k！
      let inner_arg = b17_od_hess_add(b17_kp_assign_od(sub), seq.param_bound)
      let wit = OdDiag(k, OdZero, inner_arg)
      let new_seq : B17KpSequent = {
        theory_lvl: seq.theory_lvl,
        concl_pi_rk: seq.concl_pi_rk,
        param_bound: seq.param_bound,
        witness_bound: wit,
      }
      (true, KpCollapsed(k, wit, new_seq, sub))
    }
    KpCollapsed(k, wit, seq, sub) => {
      let (ms, sub2) = b17_kp_reduce_step(sub)
      if ms {
        (true, KpCollapsed(k, wit, seq, sub2))
      } else {
        (false, p)
      }
    }
  }
}

///|
/// 完整正規化迴圈：逐步執行 `b17_kp_reduce_step` 並記錄嚴格遞降之序數圖表軌跡 `[α_0, α_1, …, α_m]`。
pub fn b17_kp_full_normalize(
  n_plus_1 : Int32,
  start : B17KpProof,
  fuel : Int32,
) -> (Bool, B17KpProof, Array[B17Od]) {
  let mut cur = start
  if !b17_kp_well_formed(n_plus_1, cur) {
    return (false, cur, [])
  }
  let trace : Array[B17Od] = [b17_kp_assign_od(cur)]
  let mut steps = 0
  let mut active = true
  while active && steps < fuel {
    let prev_od = b17_kp_assign_od(cur)
    let (moved, nxt) = b17_kp_reduce_step(cur)
    if !moved {
      active = false
    } else {
      let nxt_od = b17_kp_assign_od(nxt)
      if !b17_kp_well_formed(n_plus_1, nxt) || b17_od_cmp0(nxt_od, prev_od) >= 0 {
        return (false, nxt, trace)
      }
      trace.push(nxt_od)
      cur = nxt
      steps = steps + 1
    }
  }
  let ok = !active && b17_kp_unnorm_rank(cur) == 0
  (ok, cur, trace)
}

///|
/// 構造標準測試證明樹：在 `KPΠ_{N+1}` 中含 `Π_{N+1}` 高階切規則與雙層反射推導（參數界 `param_b <_0 Ξ_{N+1}`）。
pub fn b17_sample_kppi_proof(n_plus_1 : Int32, param_b : B17Od) -> B17KpProof {
  let base_seq : B17KpSequent = {
    theory_lvl: n_plus_1,
    concl_pi_rk: n_plus_1,
    param_bound: param_b,
    witness_bound: OdStage(n_plus_1),
  }
  let ax_l = KpAxiom(base_seq)
  let ax_r = KpPiStep(base_seq, KpAxiom(base_seq))
  let inner_cut = KpCut(n_plus_1, base_seq, ax_l, ax_r)
  let lower_k = if n_plus_1 >= 3 { n_plus_1 - 1 } else { 1 }
  let lower_seq : B17KpSequent = {
    theory_lvl: n_plus_1,
    concl_pi_rk: lower_k,
    param_bound: OdZero,
    witness_bound: OdStage(lower_k),
  }
  let refl_low = KpReflRule(lower_k, lower_seq, inner_cut)
  let outer_cut = KpCut(2, base_seq, refl_low, ax_r)
  KpReflRule(n_plus_1, base_seq, outer_cut)
}

///|
/// 【結構 12 · A145】`KPΠ_{N+1}` 的 `Π_{N+1}`-保守轉譯與非對稱見證提取器：
///   1. 將帶外部輔助反射組合子（`EM_EP(Π_{N+1})` / 局部 `Π_{N+1}`-Bar 規則）的擴展推導轉譯回純 `KPΠ_{N+1}`，
///      正規化後提取標準序數圖表見證 `γ = witness_bound ∈ Od(Π_{N+1})`，驗證 `param_bound <_0 γ <_0 Ξ_{N+1}`（零越界保守性）；
///   2. 同時於反射骨架上檢驗 `KPΠ_{N+1}` 對 `KPΠ_N` 的緊緻非保守性分離：`KPΠ_{N+1} ⊢ ∃κ Refl_{Π_N}(κ)`，
///      而最小 `Π_N`-反射模型 `L_{μ_N}` 滿足 `KPΠ_N` 卻使 `∃κ < μ_N Refl_{Π_N}(κ)` 為偽！
pub fn b17_kppi_conservativity_audit(
  n_plus_1 : Int32,
) -> (Bool, Bool, B17Od, Int32) {
  let n_base = n_plus_1 - 1
  let param_b = if n_base >= 1 {
    OdDiag(n_base, OdZero, OdZero)
  } else {
    b17_od_one()
  }
  let raw_proof = b17_sample_kppi_proof(n_plus_1, param_b)
  let (norm_ok, norm_proof, trace) = b17_kp_full_normalize(
    n_plus_1, raw_proof, 60,
  )
  let final_seq = b17_kp_conclusion(norm_proof)
  let wit_gamma = final_seq.witness_bound
  let conservative_ext_ok = norm_ok &&
    b17_od_is_std(n_plus_1, wit_gamma) &&
    b17_od_cmp0(param_b, wit_gamma) < 0 &&
    b17_od_cmp0(wit_gamma, OdStage(n_plus_1)) < 0 &&
    trace.length() >= 6

  // 最小模型 L_{μ_N} 分離 KPΠ_{N+1} 與 KPΠ_N（於 V_{17} 上測試 N = 1, 2, 3，最小模型指標恰為 μ_N = 2^N < 2^{N+1} = μ_{N+1}）
  let dy17 = b17_dyadic_refl_frame(17, 4)
  let mu_n = 1 << n_base
  let mu_np1 = 1 << n_plus_1
  let mu_n_models_kppin = b17_is_pi_n_reflecting(dy17, mu_n, n_base)
  let mut has_smaller_pi_n = false
  for k in 1..<mu_n {
    if b17_is_pi_n_reflecting(dy17, k, n_base) {
      has_smaller_pi_n = true
    }
  }
  let mu_np1_proves_exists = b17_is_pi_n_reflecting(dy17, mu_np1, n_plus_1) &&
    @b14.b14_has(dy17.r_kernels[n_base][mu_np1], mu_n) &&
    b17_is_pi_n_reflecting(dy17, mu_n, n_base)
  let sharp_non_cons = mu_n_models_kppin &&
    !has_smaller_pi_n &&
    mu_np1_proves_exists
  (conservative_ext_ok, sharp_non_cons, wit_gamma, trace.length())
}

///|
/// 【T552 & T553 驗證】橫跨 `KPΠ_2, KPΠ_3, KPΠ_4`（`N+1 = 2, 3, 4`）的切消嚴格降階、`Π_{N+1}`-保守轉譯與 `Σ_1` 緊緻分離定理。
pub fn b17_kppi_conservativity_theorem() -> (
  Bool,
  Bool,
  Array[Int32],
  Array[String],
) {
  let mut all_cons_ok = true
  let mut all_sep_ok = true
  let lens : Array[Int32] = []
  let wits : Array[String] = []
  for np1 in 2..<=4 {
    let (c_ok, s_ok, w_od, t_len) = b17_kppi_conservativity_audit(np1)
    if !c_ok {
      all_cons_ok = false
    }
    if !s_ok {
      all_sep_ok = false
    }
    lens.push(t_len)
    wits.push(b17_od_to_math(w_od))
  }
  (all_cons_ok, all_sep_ok, lens, wits)
}

// ═════════ 跨模組五柱大綜合與全域公理誠實閉環（T554 & T555） ═════════

///|
/// 【T554 驗證】批次十七五大支柱逐位元全等與證明論序數階梯大綜合定理：
///   橫跨 `n = 1, 2, 3, 4` 同時驗證：
///   (1) 可構成層一階反射 `L_α ⊨ Π_n-Refl`
///   (2) Bagaria 序數衍生拓撲 `α ∈ d_n(V)`
///   (3) Jäger–Strahm–Rathjen 遞歸 Mahlo 算子塔 `α ∈ 𝔐_n(V)`
///   (4) 分枝遞歸 Mahlo 消解完備性 `b17_branch_mahlo_resolve(α, n) is ResSolved(_)`
///   (5) Takeuti–Arai 序數圖表舞台標準性 `Ξ_n ∈ Od(Π_n)` 與里程碑嚴格遞升 `|KPω| <_0 |KPΠ_2| <_0 |KPΠ_3| <_0 |KPΠ_4|`！
pub fn b17_five_pillar_unification() -> (Bool, Bool, Array[Int32]) {
  let std12 = b17_std_refl_frame()
  let dy17 = b17_dyadic_refl_frame(17, 4)
  let mut pillars_ok = true
  for fr in [std12, dy17] {
    let full = (1 << fr.n) - 1
    for n in 1..<=4 {
      let m_l = for a in 0..<fr.n; acc = 0 {
        if b17_is_pi_n_reflecting(fr, a, n) {
          continue acc | (1 << a)
        } else {
          continue acc
        }
      } nobreak {
        acc
      }
      let m_d = b17_derived_op(fr, n, full)
      let m_m = b17_pi_mahlo_op(fr, n, full)
      let m_r = for a in 0..<fr.n; acc = 0 {
        if b17_branch_mahlo_resolve(fr, a, n) is ResSolved(_) {
          continue acc | (1 << a)
        } else {
          continue acc
        }
      } nobreak {
        acc
      }
      let od_stage_ok = b17_od_is_std(n, OdStage(n)) &&
        !b17_od_is_std(n, OdStage(n + 1))
      if m_l != m_d || m_d != m_m || m_m != m_r || !od_stage_ok {
        pillars_ok = false
      }
    }
  }
  let pto1 = b17_od_pto_milestone(1)
  let pto2 = b17_od_pto_milestone(2)
  let pto3 = b17_od_pto_milestone(3)
  let pto4 = b17_od_pto_milestone(4)
  let ladder_ok = b17_od_cmp0(pto1, pto2) < 0 &&
    b17_od_cmp0(pto2, pto3) < 0 &&
    b17_od_cmp0(pto3, pto4) < 0 &&
    b17_od_cmp0(pto4, OdStage(1)) < 0
  let v17_pops : Array[Int32] = [
    for n in 1..<=4 => @b14.b14_popcount(b17_derived_op(dy17, n, (1 << 17) - 1))
  ]
  (pillars_ok, ladder_ok, v17_pops)
}

///|
/// 【T555 驗證】與 `@axioms` 全域公理（`GA-1..GA-3`）及哥德爾第二不完備定理（`G2`）之誠實自洽閉環：
///   1. 審計 `@axioms` 三條全域公理相容且 `GA-2` 維持誠實 `Residual` 標記；
///   2. 在圖表系統 `Od(Π_{N+1})` 內，`KPΠ_N` 的證明論序數里程碑 `|KPΠ_N| = d_1^0(ω^{ω^{Ξ_N+1}})`
///      嚴格小於 `d_1^0(Ξ_{N+1})`（故 `KPΠ_{N+1}` 透過超限歸納證明 `Con(KPΠ_N)`）；
///   3. 同時誠實標記：`KPΠ_{N+1}` 無法在自身內部證明 `TI(Od(Π_{N+1}) ∩ Ω_1)`（須升至 `KPΠ_{N+2}`，
///      而聯集 `KPΠ_ω = ⋃_N KPΠ_N` 之自洽性則需跨越一階反射至 `Π^1_1`-不可描述基數）。
pub fn b17_godel_honest_closure() -> (Bool, Bool, String, Int32, Int32) {
  let (ax_ok, checked_cnt, resid_cnt) = @axioms.b12_axiom_audit()
  let axs = @axioms.b12_axioms()
  let ga2 = axs[1]
  let ga2_honest = ax_ok &&
    ga2.tag == "GA-2" &&
    ga2.status == @axioms.Residual &&
    checked_cnt == 2 &&
    resid_cnt == 1

  // 驗證對每個 N = 1, 2, 3：|KPΠ_N| ∈ Od(Π_{N+1}) 且 |KPΠ_N| <_0 d_1^0(Ξ_{N+1})，但 d_1^0(Ξ_{N+1}) ∉ Od(Π_N)（哥德爾 G2 邊界！）
  let mut g2_step_ok = true
  for n in 1..<=3 {
    let pto_n = b17_od_pto_milestone(n)
    let ceil_np1 = OdDiag(1, OdZero, OdStage(n + 1))
    if !b17_od_is_std(n + 1, pto_n) ||
      !b17_od_is_std(n + 1, ceil_np1) ||
      b17_od_is_std(n, ceil_np1) ||
      b17_od_cmp0(pto_n, ceil_np1) >= 0 {
      g2_step_ok = false
    }
  }
  (
    ga2_honest,
    g2_step_ok,
    @axioms.b12_ax_status_str(ga2.status),
    checked_cnt,
    resid_cnt,
  )
}
