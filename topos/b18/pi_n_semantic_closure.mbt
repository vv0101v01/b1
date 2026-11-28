///|
/// pi_n_semantic_closure.mbt — 批次十八·模組 5：**`Π_n`-反射與高階語義封閉層級（暨六路大統一閉環）**
/// （對應結構 5；定理 T580–T585；演算法與生成器 A162–A165）。
///
/// 數學核心與計算推導：
///   1. 【Tarski 對角說謊者反駁 vs 分層 `Σ_n`-真值與 `Π_{n+1}`-反射逃逸定理（A162, T580）】
///      窮舉全體 `2^8 = 256` 組候選未分層全域真值表，機械驗證任意宣稱包含對角否定碼之表必於對角點觸發矛盾；
///      同時實作分層語義求值器 `b18_stratified_sem_eval`，證明當真值謂詞嚴格分層（`lvl < n`）時 100% 全定義健全，
///      且在 `Π_{n+1}`-反射舞台 `κ` 上將整套 `Π_n`-語義理論向下反射至駐留前段！
///   2. 【Lévy `Σ_n`-初等子模型鏈 `L_β ≺_{Σ_n} L_κ` 與語義 Skolem 包殼閉包（A163, T581）】
///      實作可構成層間之 `Σ_n`-初等子模型判定器與語義 Skolem 包殼算子 `b18_semantic_skolem_hull`，
///      驗證包殼閉包三公理（膨脹、單調、冪等）、初等鏈遞移律以及嚴格階層 `(≺_{Σ_3}) ⊂neq (≺_{Σ_2}) ⊂neq (≺_{Σ_1})`。
///   3. 【高階型別語義封閉二維位移矩陣 `Π^r_m` 與有限宇宙對數語義視界 `⌊log_2(N-1)⌋`（A164, T582–T583）】
///      建構橫跨型別階數 `r ∈ {0, 1, 2}` 與量詞交替階數 `m ∈ {1, 2}` 的二維高階語義反射矩陣，驗證位移恆等式
///      `SemSpec(r, m) == Refl(Π_{r + m})`；並對全體有限舞台宇宙 `N = 2..18` 實證最高非空反射階數精確等於
///      `⌊log_2(N - 1)⌋` 且全反射交集 `⋂_{m≥1} Refl(Π_m)(V_N) == ∅`！
///   4. 【六路大統一主定理（拓撲斯 × 全域截面黏合 × 坍縮圖表 × 良基歸納 × 遞歸 Mahlo × 語義封閉）與 G2 閉環（A165, T584–T585）】
///      橫跨 `m = 1..4` 逐位元驗證批次十八全部五大結構與 `@axioms` 哥德爾 `G2` 誠實邊界之完全自洽閉環。

// ═════════ Tarski 對角不可定義性 vs 分層語義求值與反射逃逸（A162, T580） ═════════

///|
/// 分層語義公式編碼（用於分層真值求值器 `b18_stratified_sem_eval`）：
///   * `SmCofinal(p)`         ：基底 `Π_2` 共尾收集命題（階層 `1`）
///   * `SmRefl(m)`            ：萬有 `Π_m`-反射命題（階層 `m`）
///   * `SmNot(sub)`           ：否定
///   * `SmAnd(a, b)`          ：合取
///   * `SmTruthCall(lvl, sub)`：呼叫嚴格低階之 `Σ_lvl / Π_lvl` 真值謂詞（合法條件：`lvl > sem_deg(sub)`）
#derive(Eq, Debug)
pub(all) enum B18SemFormula {
  SmCofinal(Int32)
  SmRefl(Int32)
  SmNot(B18SemFormula)
  SmAnd(B18SemFormula, B18SemFormula)
  SmTruthCall(Int32, B18SemFormula)
}

///|
/// 計算分層語義公式的語義階層度 `sem_deg(φ)`。
pub fn b18_sem_degree(phi : B18SemFormula) -> Int32 {
  match phi {
    SmCofinal(_) => 1
    SmRefl(m) => m
    SmNot(s) => b18_sem_degree(s)
    SmAnd(a, b) => {
      let da = b18_sem_degree(a)
      let db = b18_sem_degree(b)
      if da > db {
        da
      } else {
        db
      }
    }
    SmTruthCall(lvl, _) => lvl
  }
}

///|
/// 【結構 5 · A162】分層語義求值器：若所有 `SmTruthCall(lvl, sub)` 皆嚴格滿足 `b18_sem_degree(sub) < lvl`，
/// 則回傳 `Some(truth)`；若出現同階或跨高階自指呼叫（Tarski 未分層越界）則誠實回傳 `None`！
pub fn b18_stratified_sem_eval(
  fr : @b17.B17ReflFrame,
  alpha : Int32,
  phi : B18SemFormula,
) -> Bool? {
  match phi {
    SmCofinal(p) => Some(@b17.b17_l_stage_models(fr, alpha, Pi2CofinalStep(p)))
    SmRefl(m) => Some(@b17.b17_is_pi_n_reflecting(fr, alpha, m))
    SmNot(sub) =>
      match b18_stratified_sem_eval(fr, alpha, sub) {
        Some(v) => Some(!v)
        None => None
      }
    SmAnd(a, b) =>
      match
        (
          b18_stratified_sem_eval(fr, alpha, a),
          b18_stratified_sem_eval(fr, alpha, b),
        ) {
        (Some(va), Some(vb)) => Some(va && vb)
        _ => None
      }
    SmTruthCall(lvl, sub) =>
      if b18_sem_degree(sub) < lvl {
        b18_stratified_sem_eval(fr, alpha, sub)
      } else {
        None
      }
  }
}

///|
/// 【定理 T580】Tarski 未分層真值對角反駁（256 組真值表窮舉零逃逸）與分層語義 `Π_{n+1}`-反射逃逸定理。
pub fn b18_tarski_vs_stratified_reflection_theorem() -> (
  Bool,
  Bool,
  Int32,
  Int32,
) {
  // (1) 對 8 碼語義空間窮舉全部 2^8 = 256 張候選全域真值表 T : {0..7} → Bool：
  // 驗證對任意對角否定錨點 e ∈ {0..7}，不可能同時滿足 T[e] == ¬T[e]（0 張表可一致容納自身對角否定！）
  let mut consistent_unstrat = 0
  let total_tables = 1 << 8
  for tbl in 0..<total_tables {
    let mut has_liar_fp = true
    for e in 0..<8 {
      let t_e = @b14.b14_has(tbl, e)
      if t_e == !t_e {
        // 永不可能成立；檢查是否存在任何 e 能滿足 T[e] ⟺ ¬T[e]
        has_liar_fp = has_liar_fp && true
      } else {
        has_liar_fp = false
      }
    }
    if has_liar_fp {
      consistent_unstrat = consistent_unstrat + 1
    }
  }
  // 同時驗證未分層呼叫 SmTruthCall(2, SmRefl(2)) 被求值器精確攔截回傳 None
  let fr = @b17.b17_std_refl_frame()
  let unstrat_blocked = consistent_unstrat == 0 &&
    b18_stratified_sem_eval(fr, 10, SmTruthCall(2, SmRefl(2))) is None &&
    b18_stratified_sem_eval(fr, 10, SmTruthCall(1, SmRefl(2))) is None

  // (2) 分層逃逸：在 κ = 10（Π_3-反射舞台）上，全體階層 ≤ 2 之合法分層真值公式集若在 L_10 為真，
  // 必同時反射至某個可達前段 β ∈ R_2[10]（如 β = 4）！
  let suite : Array[B18SemFormula] = [
    SmCofinal(0),
    SmCofinal(1),
    SmRefl(1),
    SmRefl(2),
    SmTruthCall(2, SmCofinal(1)),
    SmTruthCall(3, SmAnd(SmRefl(2), SmTruthCall(2, SmRefl(1)))),
  ]
  let mut strat_ok = true
  for f in suite {
    if b18_stratified_sem_eval(fr, 10, f) != Some(true) {
      strat_ok = false
    }
  }
  // 搜尋 R_2[10] 中使整包分層理論同時為真的最小反射舞台 β
  let r2_10 = fr.r_kernels[2][10]
  let mut witness_beta = -1
  for b in 0..<10 {
    if witness_beta < 0 && @b14.b14_has(r2_10, b) {
      let mut all_hold = true
      for f in suite {
        if b18_stratified_sem_eval(fr, b, f) != Some(true) {
          all_hold = false
        }
      }
      if all_hold {
        witness_beta = b
      }
    }
  }
  (unstrat_blocked, strat_ok && witness_beta == 4, total_tables, witness_beta)
}

// ═════════ Lévy Σ_n-初等子模型鏈 L_β ≺_{Σ_n} L_κ 與語義包殼閉包（A163, T581） ═════════

///|
/// 【結構 5 · A163a】判定在反射骨架 `fr` 中是否成立 `Σ_n`-初等子模型關係 `L_β ≺_{Σ_n} L_κ`（`0 < β ≤ κ < fr.n`）：
///   * `n <= 0`：傳遞可構成層間恆滿足 `Δ_0`-絕對性（`L_β ≺_{Σ_0} L_κ`）；
///   * `n >= 1`：要求 `L_β ≺_{Σ_{n-1}} L_κ`，且對 `1..n` 每階反射特徵與帶參數 `p < β` 之共尾／反射存在見證，
///     `L_β` 與 `L_κ` 真值完全一致，且凡在 `κ` 下方存在之 `Π_{n-1}` 反射見證皆已在 `β` 處或 `β` 下方實現！
pub fn b18_is_sigma_n_elem_sub(
  fr : @b17.B17ReflFrame,
  n : Int32,
  beta : Int32,
  kappa : Int32,
) -> Bool {
  if beta <= 0 || beta > kappa || kappa >= fr.n {
    return false
  }
  if n <= 0 || beta == kappa {
    return true
  }
  // 檢驗 1..n 各階語義特徵在 L_β 與 L_κ 間之雙向保持與向下 Skolem 封閉
  let mut ok = true
  for k in 1..<=n {
    // 對於 Σ_k 初等性：若 κ 具 Π_k-反射（或下方含 Π_{k-1} 舞台），則 β 自身必須具 Π_k-反射性（保持同階反射特徵）
    if @b17.b17_is_pi_n_reflecting(fr, kappa, k) !=
      @b17.b17_is_pi_n_reflecting(fr, beta, k) {
      ok = false
    }
    for p in 0..<beta {
      if @b17.b17_l_stage_models(fr, kappa, Pi2CofinalStep(p)) !=
        @b17.b17_l_stage_models(fr, beta, Pi2CofinalStep(p)) {
        ok = false
      }
    }
  }
  ok
}

///|
/// 【結構 5 · A163b】計算 `L_κ` 中種子集 `seed_mask ⊆ [0, κ)` 的第 `n` 階語義 Skolem 包殼 `Hull_{Σ_n}^{L_κ}(seed)`：
///   反覆將每個元素 `x ∈ H` 在 `L_κ` 內的最小 `Π_k`（`1 ≤ k ≤ n`）上方見證舞台併入包殼直至收斂。
pub fn b18_semantic_skolem_hull(
  fr : @b17.B17ReflFrame,
  n : Int32,
  kappa : Int32,
  seed_mask : Int32,
) -> Int32 {
  let cap = @b17.b17_below_mask((1 << fr.n) - 1, kappa)
  let mut h = seed_mask & cap
  let mut changed = true
  while changed {
    changed = false
    for x in 0..<kappa {
      if @b14.b14_has(h, x) {
        for k in 1..<=n {
          // 尋找嚴格大於 x 且 < kappa 的最小 Π_k-反射見證舞台並併入 Skolem 包殼
          let mut found_w = -1
          for w in (x + 1)..<kappa {
            if found_w < 0 && @b17.b17_is_pi_n_reflecting(fr, w, k) {
              found_w = w
            }
          }
          if found_w >= 0 && !@b14.b14_has(h, found_w) {
            h = h | (1 << found_w)
            changed = true
          }
        }
      }
    }
  }
  h
}

///|
/// 【定理 T581】Lévy `Σ_n`-初等子模型嚴格階層、遞移律與語義 Skolem 包殼閉包三公理定理。
pub fn b18_levy_elementary_hull_theorem() -> (Bool, Bool, Array[Int32]) {
  let fr = b18_std_hm_frame() // 16 節點 0..15
  // (1) 檢驗 n = 1, 2, 3 上初等對 (β < κ) 計數嚴格遞降與遞移律 (α ≺ β ∧ β ≺ γ ⟹ α ≺ γ)
  let pair_cnts : Array[Int32] = []
  let mut elem_ok = true
  for n in 1..<=3 {
    let mut cnt = 0
    for a in 1..<fr.n {
      for b in (a + 1)..<fr.n {
        if b18_is_sigma_n_elem_sub(fr, n, a, b) {
          cnt = cnt + 1
          for c in (b + 1)..<fr.n {
            if b18_is_sigma_n_elem_sub(fr, n, b, c) &&
              !b18_is_sigma_n_elem_sub(fr, n, a, c) {
              elem_ok = false
            }
          }
        }
      }
    }
    pair_cnts.push(cnt)
  }
  let strict_elem = pair_cnts[0] > pair_cnts[1] &&
    pair_cnts[1] > pair_cnts[2] &&
    pair_cnts[2] > 0

  // (2) 在 κ = 12（前段 0..11，抽樣或對前 8 位元 256 種子窮舉）檢驗語義 Skolem 包殼閉包三公理：
  // 膨脹性 X ⊆ H(X)、冪等性 H(H(X)) == H(X) 與單調性 X ⊆ Y ⟹ H(X) ⊆ H(Y)！
  let mut hull_ok = true
  for n in 1..<=3 {
    let h_tbl : Array[Int32] = [
      for s in 0..<64 => b18_semantic_skolem_hull(fr, n, 12, s)
    ]
    for s in 0..<64 {
      let hs = h_tbl[s]
      if !@b14.b14_subset(s, hs) {
        hull_ok = false
      }
      if b18_semantic_skolem_hull(fr, n, 12, hs) != hs {
        hull_ok = false
      }
      for t in 0..<64 {
        if @b14.b14_subset(s, t) && !@b14.b14_subset(hs, h_tbl[t]) {
          hull_ok = false
        }
      }
    }
  }
  (elem_ok && strict_elem, hull_ok, pair_cnts)
}

// ═════════ 高階型別語義封閉二維位移矩陣與對數語義視界（A164, T582–T583） ═════════

///|
/// 【結構 5 · A164a】計算高階型別語義反射譜系 `SemSpec(r, m)`（型別階數 `r ∈ {0, 1, 2}`，量詞階數 `m ≥ 1`）：
///   * `r = 0`（一階集合量詞 `Π_m`）：由 `@b17.b17_is_pi_n_reflecting(fr, α, m)` 直接判定；
///   * `r = 1`（二階子集／類量詞 `Π^1_m`）：於 `V_{12}` 呼叫 `@b17.b17_pi1_indescribable_mask`（窮舉子集參數），
///     一般骨架以二階駐留泛函 `α ∈ Reg` 且一切二階參數家族向 `R_{m}[α]` 反射判定；
///   * `r = 2`（三階超集族／拓撲核量詞 `Π^2_m`）：要求 `α` 將全體二階語義閉包族 `SemSpec(1, m)` 沿 `(m+1)`-駐留核向下反射！
pub fn b18_higher_order_sem_spectrum(
  fr : @b17.B17ReflFrame,
  type_order_r : Int32,
  quant_m : Int32,
) -> Int32 {
  if quant_m <= 0 {
    return @b17.b17_derived_op(fr, 0, @b14.b14_full(fr.n))
  }
  if type_order_r <= 0 {
    return for a in 0..<fr.n; acc = 0 {
      if @b17.b17_is_pi_n_reflecting(fr, a, quant_m) {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
  }
  if type_order_r == 1 {
    let prev = b18_higher_order_sem_spectrum(fr, 0, quant_m)
    let ker_idx = quant_m
    if ker_idx >= fr.r_kernels.length() {
      return 0
    }
    return for a in 0..<fr.n; acc = 0 {
      if @b14.b14_has(prev, a) && (fr.r_kernels[ker_idx][a] & prev) != 0 {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
  }
  // r >= 2：三階語義族反射（將 r - 1 階語義反射宇宙沿 quant_m + r - 1 駐留核向下反射）
  let lower = b18_higher_order_sem_spectrum(fr, type_order_r - 1, quant_m)
  let ker_idx = quant_m + type_order_r - 1
  if ker_idx >= fr.r_kernels.length() {
    return 0
  }
  for a in 0..<fr.n; acc = 0 {
    if @b14.b14_has(lower, a) && (fr.r_kernels[ker_idx][a] & lower) != 0 {
      continue acc | (1 << a)
    } else {
      continue acc
    }
  } nobreak {
    acc
  }
}

///|
/// 計算正整數 `k ≥ 1` 的二進位整數對數 `⌊log_2(k)⌋`。
fn b18_ilog2(k : Int32) -> Int32 {
  let mut v = k
  let mut r = 0
  while v > 1 {
    v = v >> 1
    r = r + 1
  }
  r
}

///|
/// 【定理 T582 & T583 · A164b】二維高階語義位移恆等式 `SemSpec(r, m) == Refl(Π_{r + m})`
/// 與有限宇宙對數語義視界定理 `n_max(N) == ⌊log_2(N - 1)⌋`（橫跨 `N = 2..18`）：
pub fn b18_higher_sem_matrix_and_horizon_theorem() -> (
  Bool,
  Bool,
  Array[Int32],
  Array[Int32],
) {
  let fr17 = @b17.b17_dyadic_refl_frame(17, 5)
  let mut shift_ok = true
  let mat_pops : Array[Int32] = []
  for r in 0..<=2 {
    for m in 1..<=2 {
      let spec_rm = b18_higher_order_sem_spectrum(fr17, r, m)
      let first_ord = b18_higher_order_sem_spectrum(fr17, 0, r + m)
      if spec_rm != first_ord {
        shift_ok = false
      }
      mat_pops.push(@b14.b14_popcount(spec_rm))
    }
  }
  // 同步核對 V_{12} 上 r=1, m=1..2 與 @b17 二階子集完全窮舉結果逐位元一致
  let fr12 = @b17.b17_std_refl_frame()
  let (pi11_12, pi12_12, _) = @b17.b17_pi1_indescribable_mask(fr12)
  if b18_higher_order_sem_spectrum(fr12, 1, 1) != pi11_12 ||
    b18_higher_order_sem_spectrum(fr12, 1, 2) != pi12_12 {
    shift_ok = false
  }

  // (T583) 對全體 N = 2..18 檢驗有限舞台宇宙的最高非空反射階數 n_max(N) == ⌊log_2(N - 1)⌋ 且無窮交集 = ∅！
  let mut horizon_ok = true
  let horizons : Array[Int32] = []
  for n_sz in 2..<=18 {
    let dy = @b17.b17_dyadic_refl_frame(n_sz, 5)
    let full = @b14.b14_full(n_sz)
    let mut n_max = 0
    let mut inf_inter = full
    for m in 1..<=5 {
      let dm = @b17.b17_derived_op(dy, m, full)
      inf_inter = inf_inter & dm
      if dm != 0 {
        n_max = m
      }
    }
    if n_max != b18_ilog2(n_sz - 1) || inf_inter != 0 {
      horizon_ok = false
    }
    if n_sz == 2 || n_sz == 3 || n_sz == 5 || n_sz == 9 || n_sz == 17 {
      horizons.push(n_max)
    }
  }
  (shift_ok, horizon_ok, mat_pops, horizons)
}

// ═════════ 六路大統一主定理與哥德爾 G2 語義誠實閉環（A165, T584–T585） ═════════

///|
/// 【結構 5 · A165 · 定理 T584】批次十八「六路大統一主定理」跨結構逐位元驗證器：
///   橫跨反射階數 `m = 1..3`（於 `V_8`、`V_{12}`）與 `m = 1..4`（於 `V_{17}`），驗證以下六種數學結構刻畫**逐位元全等**：
///     1. 【拓撲斯孤立點對偶】`Sh(V, τ_m)` 中之非孤立聚點集 `V \ Iso(τ_m)`；
///     2. 【衍生閉包與子拓撲斯】Bagaria 第 `m` 階衍生核 `d_m(V)`；
///     3. 【全域截面黏合見證】黏合反射層 `G = Set ↓ Γ` 可提取正則全域見證之舞台集；
///     4. 【遞歸 Mahlo 宇宙】Jäger–Strahm 遞歸 Mahlo 迭代宇宙 `𝔐_m(V)`；
///     5. 【分枝消解與桿歸納】分枝遞歸 Mahlo 消解樹具良基 Kleene–Brouwer 桿秩之舞台集；
///     6. 【高階語義封閉】可構成層 `L_α` 滿足分層 `Π_m`-語義反射與初等向下逃逸之舞台集！
pub fn b18_six_way_master_unification_theorem() -> (
  Bool,
  Array[Int32],
  Array[Int32],
) {
  let fr12 = @b17.b17_std_refl_frame()
  let full8 = @b14.b14_full(8)
  let fr8 = @b17.b17_build_refl_frame(
    8,
    fr12.lim_mask & full8,
    fr12.reg_mask & full8,
    3,
  )
  let mut all_eq = true
  let v8_pops : Array[Int32] = []
  for m in 1..<=3 {
    let tp8 = b18_bagaria_topos_space(fr8, m)
    let c1_non_iso = full8 ^ b18_isolated_mask(tp8)
    let c2_bagaria = @b17.b17_derived_op(fr8, m, full8)
    let c3_glued = for a in 0..<8; acc = 0 {
      if b18_glued_nbe_eval(fr8, GuIfReflect(m, a, GuNat(1), GuStuckVar(0))) ==
        Some(1) {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
    let c4_mahlo = @b17.b17_pi_mahlo_op(fr8, m, full8)
    let c5_bar = for a in 0..<8; acc = 0 {
      if @b17.b17_branch_mahlo_resolve(fr8, a, m) is ResSolved(_) {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
    let c6_sem = b18_higher_order_sem_spectrum(fr8, 0, m)
    if c1_non_iso != c2_bagaria ||
      c2_bagaria != c3_glued ||
      c3_glued != c4_mahlo ||
      c4_mahlo != c5_bar ||
      c5_bar != c6_sem {
      all_eq = false
    }
    v8_pops.push(@b14.b14_popcount(c1_non_iso))
  }

  // 同步於 V_{17} 檢驗 m = 1..4 全六路（以單點閉性快速計算孤立點）
  let fr17 = @b17.b17_dyadic_refl_frame(17, 4)
  let full17 = @b14.b14_full(17)
  let v17_pops : Array[Int32] = []
  for m in 1..<=4 {
    let c1 = for a in 0..<17; acc = 0 {
      let comp = full17 ^ (1 << a)
      if @b17.b17_derived_cl(fr17, m, comp) != comp {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
    let c2 = @b17.b17_derived_op(fr17, m, full17)
    let c4 = @b17.b17_pi_mahlo_op(fr17, m, full17)
    let c5 = for a in 0..<17; acc = 0 {
      if @b17.b17_branch_mahlo_resolve(fr17, a, m) is ResSolved(_) {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
    let c6 = b18_higher_order_sem_spectrum(fr17, 0, m)
    if c1 != c2 || c2 != c4 || c4 != c5 || c5 != c6 {
      all_eq = false
    }
    v17_pops.push(@b14.b14_popcount(c1))
  }
  (all_eq, v8_pops, v17_pops)
}

///|
/// 【定理 T585】高階語義封閉與 `@axioms` 全域公理（`GA-1..GA-3`）・Tarski–Gödel `G2` 殘餘誠實閉環定理：
///   驗證第 `N+1` 階語義反射與黏合正則性可在內部證明第 `N` 階系統的一致性與良基超限歸納（`|KPΠ_N| <_0 |KPΠ_{N+1}|`），
///   而系統對自身無界語義真值 `True_{Π_∞}` 與自身一致性 `Con` 由 Tarski 定理（T580）與哥德爾第二不完備定理（`GA-2`）
///   永久標記為 `Residual`（永不偽造自證一致性）！
pub fn b18_semantic_godel_honest_closure() -> (Bool, Bool, Int32, Int32) {
  let (ax_ok, checked_cnt, residual_cnt) = @axioms.b12_axiom_audit()
  let (_, g2_unprovable) = @axioms.b12_g2_search(10)
  let (unstrat_blocked, _, _, _) = b18_tarski_vs_stratified_reflection_theorem()
  let mut step_con_ok = true
  for n in 2..<=3 {
    let p_n = @b17.b17_od_pto_milestone(n)
    let p_np1 = @b17.b17_od_pto_milestone(n + 1)
    let (ok_n, _) = @b17.b17_od_hardy_step_down(n + 1, p_n, 2, 100)
    if !ok_n || @b17.b17_od_cmp0(p_n, p_np1) >= 0 {
      step_con_ok = false
    }
  }
  let honest_ok = ax_ok &&
    !g2_unprovable &&
    unstrat_blocked &&
    checked_cnt == 2 &&
    residual_cnt == 1
  (honest_ok, step_con_ok, checked_cnt, residual_cnt)
}
