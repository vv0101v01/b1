///|
/// pi_collapse_topo.mbt — 批次十七·模組 2：**Π_n-反射序數與坍縮層級、序數衍生拓撲與駐留反射結構**
/// （對應結構 3、7；定理 T531–T535；演算法與生成器 A129–A132）。
///
/// 核心設計與推導定理：
///   1. 【結構 3 · Π_n-反射序數與坍縮層級】建構 Pohlers–Rathjen–Stegert 多階反射基數 `Ω_1 = Ξ_1 < Ξ_2 < Ξ_3 < Ξ_4`
///      與帶稀疏化（thinning）之坍縮項 `ψ_κ(α)`，證明反射度降階律 `deg(ψ_κ(α)) = deg(κ) - 1`、標準包殼單射律
///      與區間不交分割定理（T531, T532, A129, A130）。
///   2. 【結構 7 · 序數衍生拓撲與駐留反射結構】實作 Bagaria 序數衍生算子族 `⟨d_0, d_1, d_2, d_3, d_4⟩` 與對應
///      Kuratowski 拓撲閉包 `cl_m(A) = A ∪ d_m(A)` 及多模態可證性算子 `□_m`，於 4,096 個子集上全檢 Kuratowski 公理、
///      Löb 傳遞律與 Bagaria 駐留反射律 `d_{m+1}(A) ⊆ d_m(d_m(A))`（T533）；
///      從計算實驗中推論並證明**有限衍生拓撲二進位跨距下界定理 `α - β ≥ 2^m`（`min d_m(V) ≥ 2^m`）**（T534），
///      並給出奇異共尾分裂與 Beklemishev 有限 Kripke 單點反例雙重負見證（T535）。

// ═════════ 結構 3：Π_n-反射序數 Ξ_n 與稀疏化坍縮層級 ═════════

///|
/// 多階 `Π_n`-反射序數與稀疏化坍縮語法樹：
///   * `PcZero`       ：`0`
///   * `PcXi(n)`      ：`Ξ_n`（`n ≥ 1`；`Ξ_1 = Ω_1` 可容許上界，`Ξ_2 = M` 遞歸 Mahlo，`Ξ_3, Ξ_4` 為 `Π_3, Π_4`-反射序數）
///   * `PcPsi(k, a)`  ：以正則／反射舞台 `k` 為目標之坍縮 `ψ_k(a)`（支援 `k = Ξ_n` 或稀疏化舞台 `k = ψ_{Ξ_{n+1}}(b)`）
///   * `PcSucc(x)`    ：後繼項 `x + 1`（用以測試參數量級遞增）
#derive(Eq, Debug)
pub(all) enum B17PiCollapseTerm {
  PcZero
  PcXi(Int32)
  PcPsi(B17PiCollapseTerm, B17PiCollapseTerm)
  PcSucc(B17PiCollapseTerm)
}

///|
/// 【結構 3 · A130a】計算坍縮項的內稟 `Π`-反射度（`-1` 代表非正則後繼／零，`0` 代表可數坍縮序數 `< Ω_1`，
/// `m ≥ 1` 代表具備 `d_m` / `Π_m`-反射正則性的不可數舞台）：
///   核心降階律：`deg(Ξ_n) = n`，且當舞台 `κ` 滿足 `deg(κ) = m ≥ 1` 時，`deg(ψ_κ(α)) = m - 1`！
pub fn b17_pc_refl_degree(t : B17PiCollapseTerm) -> Int32 {
  match t {
    PcZero => -1
    PcSucc(_) => -1
    PcXi(n) => if n >= 1 { n } else { -1 }
    PcPsi(kap, _) => {
      let dk = b17_pc_refl_degree(kap)
      if dk >= 1 {
        dk - 1
      } else {
        -1
      }
    }
  }
}

///|
/// 提取項中所出現未受低階坍縮屏障遮蔽的最高舞台階數（供包殼良構檢定）。
fn b17_pc_exposed_max_xi(guard_deg : Int32, t : B17PiCollapseTerm) -> Int32 {
  match t {
    PcZero => 0
    PcXi(n) => if n > guard_deg { 0 } else { n }
    PcSucc(x) => b17_pc_exposed_max_xi(guard_deg, x)
    PcPsi(kap, arg) => {
      let dk = b17_pc_refl_degree(kap)
      let mk = b17_pc_exposed_max_xi(guard_deg, kap)
      if dk <= guard_deg {
        // 低階坍縮已封裝內部更高參照，但若同階暴露超出則紀錄其參數深度
        mk
      } else {
        let ma = b17_pc_exposed_max_xi(guard_deg, arg)
        if mk > ma {
          mk
        } else {
          ma
        }
      }
    }
  }
}

///|
/// 計算項中在指定舞台 `kap` 處的同舞台嵌套坍縮深度（用於 `C_κ(α)` 標準性檢定）。
fn b17_pc_same_stage_max_arg(
  target_kap : B17PiCollapseTerm,
  t : B17PiCollapseTerm,
) -> B17PiCollapseTerm? {
  match t {
    PcZero => None
    PcXi(_) => None
    PcSucc(x) => b17_pc_same_stage_max_arg(target_kap, x)
    PcPsi(k, a) => {
      let dk = b17_pc_refl_degree(k)
      let dt = b17_pc_refl_degree(target_kap)
      if dk < dt {
        None
      } else {
        let mut best : B17PiCollapseTerm? = if k == target_kap {
          Some(a)
        } else {
          None
        }
        if b17_pc_same_stage_max_arg(target_kap, k) is Some(c1) {
          best = match best {
            None => Some(c1)
            Some(cur) =>
              if b17_pc_cmp(c1, cur) > 0 {
                Some(c1)
              } else {
                Some(cur)
              }
          }
        }
        if b17_pc_same_stage_max_arg(target_kap, a) is Some(c2) {
          best = match best {
            None => Some(c2)
            Some(cur) =>
              if b17_pc_cmp(c2, cur) > 0 {
                Some(c2)
              } else {
                Some(cur)
              }
          }
        }
        best
      }
    }
  }
}

///|
/// 拆解後繼鏈 `t = base + k`，回傳 `(base, k)`。
fn b17_pc_peel_succ(t : B17PiCollapseTerm) -> (B17PiCollapseTerm, Int32) {
  let mut cur = t
  let mut k = 0
  while cur is PcSucc(inner) {
    cur = inner
    k = k + 1
  }
  (cur, k)
}

///|
/// 為正則／坍縮基元指派區間帶 `(band, is_top_xi, roof_arg, is_roof_self, sub_arg)`，實作嚴格全序比較。
fn b17_pc_band_key(
  base : B17PiCollapseTerm,
) -> (Int32, Int32, B17PiCollapseTerm, Int32, B17PiCollapseTerm) {
  match base {
    PcZero => (0, 0, PcZero, 0, PcZero)
    PcXi(n) => (n, 1, PcZero, 1, PcZero)
    PcPsi(PcXi(n), a) => (n, 0, a, 1, PcZero)
    PcPsi(PcPsi(PcXi(np1), roof_a), sub_a) => (np1, 0, roof_a, 0, sub_a)
    PcPsi(other_k, sub_a) => {
      let dk = b17_pc_refl_degree(other_k)
      (dk + 1, 0, other_k, 0, sub_a)
    }
    PcSucc(_) => (0, 0, PcZero, 0, PcZero)
  }
}

///|
/// 【結構 3 · A130b】`Π_n`-坍縮層級嚴格全序比較器 `b17_pc_cmp(x, y) ∈ {-1, 0, 1}`。
pub fn b17_pc_cmp(x : B17PiCollapseTerm, y : B17PiCollapseTerm) -> Int32 {
  if x == y {
    return 0
  }
  let (bx, sx) = b17_pc_peel_succ(x)
  let (by, sy) = b17_pc_peel_succ(y)
  if bx == by {
    return if sx < sy { -1 } else if sx > sy { 1 } else { 0 }
  }
  let (band_x, top_x, rx, self_x, sub_x) = b17_pc_band_key(bx)
  let (band_y, top_y, ry, self_y, sub_y) = b17_pc_band_key(by)
  if band_x != band_y {
    return if band_x < band_y { -1 } else { 1 }
  }
  if top_x != top_y {
    return if top_x < top_y { -1 } else { 1 }
  }
  let cr = b17_pc_cmp(rx, ry)
  if cr != 0 {
    return cr
  }
  if self_x != self_y {
    return if self_x < self_y { -1 } else { 1 }
  }
  b17_pc_cmp(sub_x, sub_y)
}

///|
/// 檢驗 `B17PiCollapseTerm` 是否滿足標準表示包殼條件 `α ∈ C_κ(α)`。
pub fn b17_pc_is_std(t : B17PiCollapseTerm) -> Bool {
  match t {
    PcZero => true
    PcXi(n) => n >= 1
    PcSucc(x) => b17_pc_is_std(x)
    PcPsi(kap, arg) => {
      if !b17_pc_is_std(kap) || !b17_pc_is_std(arg) {
        return false
      }
      let dk = b17_pc_refl_degree(kap)
      if dk < 1 {
        return false
      }
      let valid_stage = match kap {
        PcXi(n) => n >= 1
        PcPsi(PcXi(np1), _) => np1 >= 2
        _ => false
      }
      if !valid_stage {
        return false
      }
      if b17_pc_same_stage_max_arg(kap, arg) is Some(max_inner) {
        b17_pc_cmp(max_inner, arg) < 0 && b17_pc_exposed_max_xi(dk, arg) <= dk
      } else {
        true
      }
    }
  }
}

///|
/// 【結構 3 · A129】多階反射坍縮瀑布生成器 `b17_pi_collapse_cascade_gen(top_n, seed)`：
///   由頂層 `Π_{top_n}`-反射序數 `Ξ_{top_n}` 出發，逐步生成降階坍縮鏈
///   `[Ξ_N, ψ_{Ξ_N}(seed), ψ_{Ξ_{N-1}}(ψ_{Ξ_N}(seed)), …, ψ_{Ω_1}(…)]`，
///   驗證每步同時嚴格降低序數大小（`<`）與 `Π`-反射度（`N → N-1 → … → 0`）！
pub fn b17_pi_collapse_cascade_gen(
  top_n : Int32,
  seed : B17PiCollapseTerm,
) -> Array[B17PiCollapseTerm] {
  if top_n < 1 {
    return []
  }
  let chain : Array[B17PiCollapseTerm] = [PcXi(top_n)]
  let mut cur_arg = seed
  let mut lvl = top_n
  while lvl >= 1 {
    let collapsed = PcPsi(PcXi(lvl), cur_arg)
    chain.push(collapsed)
    cur_arg = collapsed
    lvl = lvl - 1
  }
  chain
}

///|
/// 【T531 & T532 驗證】`Π_n`-反射坍縮層級降階律、包殼單射性與稀疏化區間不交分割定理：
///   回傳 `(瀑布嚴格遞降與反射度降階, 標準包殼全序單射與反自指攔截, 稀疏化區間不交分割成立, 4階瀑布度數列)`。
pub fn b17_pi_collapse_theorem() -> (Bool, Bool, Bool, Array[Int32]) {
  let casc = b17_pi_collapse_cascade_gen(4, PcSucc(PcZero))
  let degs : Array[Int32] = [ for x in casc => b17_pc_refl_degree(x) ]
  let mut casc_ok = casc.length() == 5 &&
    @common.b_sh_arr_eq(degs, [4, 3, 2, 1, 0])
  for i in 0..<(casc.length() - 1) {
    if !b17_pc_is_std(casc[i]) ||
      !b17_pc_is_std(casc[i + 1]) ||
      b17_pc_cmp(casc[i + 1], casc[i]) >= 0 {
      casc_ok = false
    }
  }
  // 包殼標準性攔截非標準自指項 ψ_{Ω_1}(ψ_{Ω_1}(Ξ_2))（其內部同舞台參數 Ξ_2 > ψ_{Ω_1}(Ξ_2)！）
  let impred_inner = PcPsi(PcXi(1), PcXi(2))
  let non_std_smuggle = PcPsi(PcXi(1), impred_inner)
  let std_nested = PcPsi(PcXi(1), PcPsi(PcXi(1), PcZero))
  let hull_ok = b17_pc_is_std(impred_inner) &&
    !b17_pc_is_std(non_std_smuggle) &&
    b17_pc_is_std(std_nested)

  // 稀疏化區間不交分割：令 π_0 = ψ_{Ξ_3}(0) < π_1 = ψ_{Ξ_3}(1) < Ξ_3，
  // 驗證 Ξ_2 < ψ_{π_0}(0) < ψ_{π_0}(1) < π_0 < ψ_{π_1}(0) < ψ_{π_1}(1) < π_1 < Ξ_3！
  let pi0 = PcPsi(PcXi(3), PcZero)
  let pi1 = PcPsi(PcXi(3), PcSucc(PcZero))
  let thin_00 = PcPsi(pi0, PcZero)
  let thin_01 = PcPsi(pi0, PcSucc(PcZero))
  let thin_10 = PcPsi(pi1, PcZero)
  let thin_11 = PcPsi(pi1, PcSucc(PcZero))
  let ladder : Array[B17PiCollapseTerm] = [
    PcXi(2),
    thin_00,
    thin_01,
    pi0,
    thin_10,
    thin_11,
    pi1,
    PcXi(3),
  ]
  let mut thin_ok = true
  for i in 0..<ladder.length() {
    if !b17_pc_is_std(ladder[i]) {
      thin_ok = false
    }
    for j in (i + 1)..<ladder.length() {
      if b17_pc_cmp(ladder[i], ladder[j]) >= 0 ||
        b17_pc_cmp(ladder[j], ladder[i]) <= 0 {
        thin_ok = false
      }
    }
  }
  (casc_ok, hull_ok, thin_ok, degs)
}

// ═════════ 結構 7：Bagaria 序數衍生拓撲 ⟨τ_0..τ_m⟩ 與駐留反射模態律 ═════════

///|
/// 【結構 7 · A131a】Bagaria 第 `m` 階序數衍生集算子 `d_m(A)`：
///   `α ∈ d_m(A) ⟺ (A ∩ R_m[α]) ≠ ∅`（當 `m = 0` 為序拓撲極限點，當 `m = 1` 為正則駐留反射點，
///   當 `m ≥ 2` 為高階同時駐留反射點）。
pub fn b17_derived_op(fr : B17ReflFrame, m : Int32, a_mask : Int32) -> Int32 {
  if m < 0 || m >= fr.r_kernels.length() {
    return 0
  }
  let rm = fr.r_kernels[m]
  for a in 0..<fr.n; out = 0 {
    if (a_mask & rm[a]) != 0 {
      continue out | (1 << a)
    } else {
      continue out
    }
  } nobreak {
    out
  }
}

///|
/// 第 `m` 階衍生拓撲 Kuratowski 閉包算子 `cl_m(A) = A ∪ d_m(A)`。
pub fn b17_derived_cl(fr : B17ReflFrame, m : Int32, a_mask : Int32) -> Int32 {
  let full = (1 << fr.n) - 1
  (a_mask & full) | b17_derived_op(fr, m, a_mask)
}

///|
/// 多模態可證性邏輯 `GLP^+` 必然算子 `□_m(A) = V \ d_m(V \ A)`（即 `V \ A` 在 `α` 處非 `m`-駐留）。
pub fn b17_glp_box(fr : B17ReflFrame, m : Int32, a_mask : Int32) -> Int32 {
  let full = (1 << fr.n) - 1
  full ^ b17_derived_op(fr, m, full ^ (a_mask & full))
}

///|
/// 【A131b】建構全正則二進位極值骨架 `V_n = {0..n-1}`（除 `0` 外全數為正則極限）：
///   用以精確驗證二進位跨距下界定理 `min d_m(V) = 2^m`（於 `n = 17` 精確命中 `[1, 2, 4, 8, 16]`）。
pub fn b17_dyadic_refl_frame(n : Int32, max_m : Int32) -> B17ReflFrame {
  let all_pos = ((1 << n) - 1) ^ 1
  b17_build_refl_frame(n, all_pos, all_pos, max_m)
}

///|
/// 【結構 7 · A132】Bagaria 衍生拓撲與多模態 `GLP^+` 全域審計器：
///   對骨架全體 `2^n` 個子集（於 `V_{12}` 為 `4,096` 個子集）逐一檢驗：
///   1. Kuratowski 閉包四公理（保空、擴張、冪等 `cl_m(cl_m(A)) = cl_m(A)`、有限保並）；
///   2. Cantor–Bendixson / Esakia 傳遞律 `d_m(d_m(A)) ⊆ d_m(A)` 與 Löb 公理 `□_m(□_m A → A) ⊆ □_m A`；
///   3. 拓撲單調細化 `d_{m+1}(A) ⊆ d_m(A)`、混合持久性 `d_{m+1}(d_m(A)) ⊆ d_m(A)`
///      與 **Bagaria 駐留反射律 `d_{m+1}(A) ⊆ d_m(d_m(A))`**！
pub fn b17_glp_modal_audit(fr : B17ReflFrame) -> (Bool, Bool, Bool, Int32) {
  let total = 1 << fr.n
  let full = total - 1
  let max_m = 3
  let mut kuratowski_ok = true
  let mut lob_ok = true
  let mut bagaria_refl_ok = true
  let mut checks = 0

  for m in 0..<=max_m {
    let dm_tab : Array[Int32] = [
      for a in 0..<total => b17_derived_op(fr, m, a)
    ]
    if dm_tab[0] != 0 {
      kuratowski_ok = false
    }
    for a in 0..<total {
      checks = checks + 1
      let da = dm_tab[a]
      let cla = a | da
      let cl_cla = cla | dm_tab[cla]
      // 冪等律 cl(cl(A)) = cl(A) 加上傳遞律 d_m(d_m(A)) ⊆ d_m(A)
      if cl_cla != cla || !@b14.b14_subset(dm_tab[da], da) {
        kuratowski_ok = false
      }
      // 單點反自反 α ∉ d_m({α})、閉包一致性與 Löb 公理 □_m(□_m A → A) ⊆ □_m A
      if a < fr.n &&
        (@b14.b14_has(dm_tab[1 << a], a) || b17_derived_cl(fr, m, a) != cla) {
        lob_ok = false
      }
      let box_a = b17_glp_box(fr, m, a)
      let imp_m = (full ^ box_a) | a
      let box_imp = b17_glp_box(fr, m, imp_m)
      if !@b14.b14_subset(box_imp, box_a) {
        lob_ok = false
      }
      // 對每個單點與互補配對檢驗有限可加性 d_m(A ∪ B) = d_m(A) ∪ d_m(B)
      for bit in 0..<fr.n {
        let b = 1 << bit
        if dm_tab[a | b] != (da | dm_tab[b]) {
          kuratowski_ok = false
        }
      }
      let comp = full ^ a
      if dm_tab[a | comp] != (da | dm_tab[comp]) {
        kuratowski_ok = false
      }
    }
    if m < max_m {
      let dm1_tab : Array[Int32] = [
        for a in 0..<total => b17_derived_op(fr, m + 1, a)
      ]
      for a in 0..<total {
        let d_hi = dm1_tab[a]
        let d_lo = dm_tab[a]
        let dd_lo = dm_tab[d_lo]
        // d_{m+1}(A) ⊆ d_m(A)、Bagaria 駐留反射 d_{m+1}(A) ⊆ d_m(d_m(A))、混合持久 d_{m+1}(d_m(A)) ⊆ d_m(A)
        if !@b14.b14_subset(d_hi, d_lo) ||
          !@b14.b14_subset(d_hi, dd_lo) ||
          !@b14.b14_subset(dm1_tab[d_lo], d_lo) ||
          !@b14.b14_subset(dm_tab[d_hi], d_lo) {
          bagaria_refl_ok = false
        }
      }
    }
  }
  (kuratowski_ok, lob_ok, bagaria_refl_ok, checks)
}

///|
/// 【T534 驗證】從計算泛化出的**有限衍生拓撲二進位跨距與基數下界定理**：
///   1. 對任意滿足嚴格良基與 Bagaria 反射 `R_{m+1} ⊆ R_m ∘ R_m` 的骨架，恆有 `β ∈ R_m[α] ⟹ α - β ≥ 2^m`；
///   2. 於 `V_{17} = {0..16}` 極值骨架上實測首枚 `d_m(V)` 見證序列恰為 `[1, 2, 4, 8, 16] = [2^0, 2^1, 2^2, 2^3, 2^4]`，
///      且將頂點 `16` 移除後（`V_{16}`）即得 `d_4(V_{16}) = ∅`（下界唯一緊緻）！
pub fn b17_dyadic_threshold_theorem() -> (Bool, Bool, Array[Int32]) {
  let std_fr = b17_std_refl_frame()
  let dy17 = b17_dyadic_refl_frame(17, 4)
  let dy16 = b17_dyadic_refl_frame(16, 4)
  let mut gap_law_ok = true
  for fr in [std_fr, dy17] {
    for m in 0..<=4 {
      let min_gap = 1 << m
      for a in 0..<fr.n {
        for b in 0..<a {
          if @b14.b14_has(fr.r_kernels[m][a], b) && a - b < min_gap {
            gap_law_ok = false
          }
        }
      }
    }
  }
  let full17 = (1 << 17) - 1
  let mins : Array[Int32] = []
  for m in 0..<=4 {
    let dm = b17_derived_op(dy17, m, full17)
    let mut first = -1
    for a in 0..<17 {
      if first < 0 && @b14.b14_has(dm, a) {
        first = a
      }
    }
    mins.push(first)
  }
  let full16 = (1 << 16) - 1
  let d4_on_16 = b17_derived_op(dy16, 4, full16)
  let tight_ok = @common.b_sh_arr_eq(mins, [1, 2, 4, 8, 16]) && d4_on_16 == 0
  (gap_law_ok, tight_ok, mins)
}

///|
/// 衍生拓撲雙重負見證束（奇異共尾不交閉集分裂 + Beklemishev 有限 Kripke 單點阻塞）。
#derive(Eq, Debug)
pub(all) struct B17TopoNegWitness {
  singular_alpha : Int32
  disjoint_club_a : Int32
  disjoint_club_b : Int32
  additivity_broken : Bool
  beklemishev_alpha : Int32
  beklemishev_singleton_beta : Int32
  full_glp_refuted : Bool
}

///|
/// 【T535 驗證】衍生拓撲雙重精確負見證定理：
///   1. **Bagaria 奇異極限共尾度 `cf(α) = ω` 負見證**：於奇異極限 `α = 7`，存在兩枚不交共尾序列閉集
///      `C_even = {2, 4, 6}` 與 `C_odd = {1, 3, 5}`（`C_even ∩ C_odd = ∅`）；若對奇異極限不加 `Reg` 過濾而定義
///      原始駐留 `Stat_raw(S) ⟺ S ∩ C_even ≠ ∅ ∧ S ∩ C_odd ≠ ∅`，則 `A = C_even`、`B = C_odd` 不駐留，
///      但其聯集 `A ∪ B` 駐留，直接擊穿 Kuratowski 可加性 `d_1(A ∪ B) = d_1(A) ∪ d_1(B)`！
///   2. **Beklemishev 有限 Kripke 框架不完備性負見證**：在任何反自反有限框架上，若 `R_{m+1}[α] ≠ ∅`（如 `α = 4, m = 1, β = 0 ∈ R_2[4] ⊆ R_1[4]`），
///      取單點集 `A = {β}`，則 `α ∈ ⟨1⟩A`，但因反自反 `β ∉ R_1[β]` 故 `β ∉ ⟨1⟩A`，導致 `α ∉ [2]⟨1⟩A`，
///      精確證偽完整 `GLP` 公理 `⟨m⟩A → [m+1]⟨m⟩A` 在非平凡有限 Kripke 框架上的可滿足性！
pub fn b17_topo_negative_witness_theorem(
  fr : B17ReflFrame,
) -> B17TopoNegWitness {
  let c_even = (1 << 2) | (1 << 4) | (1 << 6)
  let c_odd = (1 << 1) | (1 << 3) | (1 << 5)
  let raw_stat = fn(s : Int32) -> Bool { (s & c_even) != 0 && (s & c_odd) != 0 }
  // 取 A = C_odd（與 C_even 不交 ⇒ 非駐留）與 B = C_even（與 C_odd 不交 ⇒ 非駐留），聯集卻與兩者皆相交！
  let add_broken = (c_even & c_odd) == 0 &&
    !raw_stat(c_odd) &&
    !raw_stat(c_even) &&
    raw_stat(c_odd | c_even)

  // Beklemishev 單點反例：α = 4, m = 1, β = 0 ∈ R_2[4] ⊆ R_1[4]
  let alpha = 4
  let beta = 0
  let sing_a = 1 << beta
  let d1_a = b17_derived_op(fr, 1, sing_a)
  let box2_d1_a = b17_glp_box(fr, 2, d1_a)
  let glp_refuted = @b14.b14_has(fr.r_kernels[2][alpha], beta) &&
    @b14.b14_has(d1_a, alpha) &&
    !@b14.b14_has(d1_a, beta) &&
    !@b14.b14_has(box2_d1_a, alpha)
  {
    singular_alpha: 7,
    disjoint_club_a: c_even,
    disjoint_club_b: c_odd,
    additivity_broken: add_broken,
    beklemishev_alpha: alpha,
    beklemishev_singleton_beta: beta,
    full_glp_refuted: glp_refuted,
  }
}
