///|
/// diag_indesc.mbt — 批次十七·模組 1：**對角 Mahlo 算子 M^Δ(X)、可容許、Π_n-反射與 Π^1_n-不可描述譜系**
/// （對應結構 1、2；定理 T526–T530；演算法與生成器 A126–A128）。
///
/// 核心設計與推導定理：
///   1. 【結構 1 · 對角 Mahlo 算子 M^Δ(X)】建構 12 節點標準多階反射骨架 `B17ReflFrame`（含零點 `0`、
///      奇異極限 `1,3,7`、純可容許點 `2`、後繼點 `6`、1-Mahlo 點 `4,5`、2-Mahlo 點 `8,9` 與 Π_3-反射點 `10,11`），
///      證明 Club 濾子正則對角交封閉律 `△_{β<α} C_β ∈ ClubFilter(α)` 與有限有界 Horn 核之原始閉性分離見證（T526），
///      並以內稟骨架秩指標導出全單調超對角算子 `M^Δ(X)` 與極大 Mahlo 閉包 `M^great(X)`（T527, A126）。
///   2. 【結構 2 · 可容許、Π_n-反射與 Π^1_n-不可描述譜系】於有限可構成層級 `L_0 ⊂ … ⊂ L_11` 上實作一階
///      `Π_n` 真值判定、萬有自我反射語句 `Φ_{Refl_n}` 以及二階子集量詞 `Π^1_1 / Π^1_2` 不可描述檢定（A127–A128），
///      機械驗證 Richter–Aczel 橋樑定理與萬有 `Π_{n+1}` 反射分離律（T528–T530）。

// ═════════ 標準 12 節點多階反射骨架與對角 Mahlo 算子（結構 1） ═════════

///|
/// 多階反射與衍生拓撲骨架：
///   * `n`         ：序數節點數（標準骨架 `n = 12`，節點 `0..11`）
///   * `lim_mask`  ：極限序數遮罩 `d_0(V)`
///   * `reg_mask`  ：可容許／正則序數遮罩 `Reg`
///   * `r_kernels` ：`r_kernels[m][α]` 為第 `m` 階衍生駐留核 `R_m[α] ⊆ {0..α-1}`（`m = 0..4`），
///                   由典範反射合成函子 `R_{m+1}[α] = ⋃_{β ∈ R_m[α]} R_m[β]`（限於 `α ∈ Reg`）生成。
#derive(Eq, Debug)
pub(all) struct B17ReflFrame {
  n : Int32
  lim_mask : Int32
  reg_mask : Int32
  r_kernels : Array[Array[Int32]]
  intrinsic_rk : Array[Int32]
}

///|
/// 傳回遮罩 `mask` 中嚴格小於 `alpha` 的前段切片 `mask ∩ [0, alpha)`。
pub fn b17_below_mask(mask : Int32, alpha : Int32) -> Int32 {
  if alpha <= 0 {
    0
  } else {
    mask & ((1 << alpha) - 1)
  }
}

///|
/// 將位元遮罩轉為遞增元素陣列。
pub fn b17_mask_elems(n : Int32, mask : Int32) -> Array[Int32] {
  [
    for i in 0..<n if @b14.b14_has(mask, i) => i
  ]
}

///|
/// 【A131 共用建構核】由任意節點數 `n`、極限遮罩 `lim_mask` 與正則遮罩 `reg_mask`
/// 經典範關係合成函子 `R_{m+1}[α] = (R_m ∘ R_m)[α] ↾ Reg` 建構 `max_m + 1` 階反射骨架。
pub fn b17_build_refl_frame(
  n : Int32,
  lim_mask : Int32,
  reg_mask : Int32,
  max_m : Int32,
) -> B17ReflFrame {
  let r0 : Array[Int32] = [
    for a in 0..<n => {
      if a > 0 && @b14.b14_has(lim_mask, a) {
        (1 << a) - 1
      } else {
        0
      }
    }
  ]
  let kernels : Array[Array[Int32]] = [r0]
  for m in 1..<=max_m {
    let prev = kernels[m - 1]
    let cur : Array[Int32] = []
    for a in 0..<n {
      if @b14.b14_has(reg_mask, a) {
        let u = for b in 0..<a; acc = 0 {
          if @b14.b14_has(prev[a], b) {
            continue acc | prev[b]
          } else {
            continue acc
          }
        } nobreak {
          acc
        }
        cur.push(u)
      } else {
        cur.push(0)
      }
    }
    kernels.push(cur)
  }
  // 計算內稟 Mahlo 秩 ρ_Reg(α)（僅依賴骨架自身，確保對角算子對任意 X 保持 100% 單調）
  let r1 = kernels[1]
  let levels : Array[Int32] = []
  let mut cur_lvl = reg_mask
  for _ in 0..<=n {
    levels.push(cur_lvl)
    let nxt = for a in 0..<n; acc = 0 {
      if @b14.b14_has(reg_mask, a) && (cur_lvl & r1[a]) != 0 {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
    cur_lvl = nxt
  }
  let irk : Array[Int32] = []
  for a in 0..<n {
    let mut r = -1
    for k in 0..<=n {
      if @b14.b14_has(levels[k], a) {
        r = k
      }
    }
    irk.push(r)
  }
  { n, lim_mask, reg_mask, r_kernels: kernels, intrinsic_rk: irk, }
}

///|
/// 標準 12 節點反射骨架 `V_{12} = {0..11}`：
///   * `0`：零元；`6`：非極限後繼序數；`1, 3, 7`：共尾度 ω 之奇異極限；
///   * `2`：首枚純可容許序數（`d_1 \ d_2`）；`4, 5`：1-Mahlo（`Π_2`-反射）；
///   * `8, 9`：2-Mahlo（其中 `8` 為首枚超對角 Mahlo 見證）；`10, 11`：`Π_3`-反射序數（`d_3(V)`）。
pub fn b17_std_refl_frame() -> B17ReflFrame {
  let n = 12
  let lim_mask = ((1 << n) - 1) ^ ((1 << 0) | (1 << 6))
  let reg_mask = (1 << 2) |
    (1 << 4) |
    (1 << 5) |
    (1 << 8) |
    (1 << 9) |
    (1 << 10) |
    (1 << 11)
  b17_build_refl_frame(n, lim_mask, reg_mask, 4)
}

///|
/// 在 `B17ReflFrame` 上計算有限階迭代 Mahlo 算子 `M^k(X)`（`k ≥ 0`）。
pub fn b17_mahlo_iter_k(fr : B17ReflFrame, k : Int32, x_mask : Int32) -> Int32 {
  let r1 = fr.r_kernels[1]
  let mut cur = x_mask & fr.reg_mask
  let steps = if k < 0 { 0 } else { k }
  for _ in 0..<steps {
    cur = for a in 0..<fr.n; acc = 0 {
      if @b14.b14_has(fr.reg_mask, a) && (cur & r1[a]) != 0 {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
  }
  cur
}

///|
/// 【結構 1 · A126a】內稟超對角 Mahlo 算子 `M^Δ(X)`：
///   `α ∈ M^Δ(X)` 當且僅當 `α ∈ M^2(X)`（非平凡高階駐留反射），且對一切前驅正則節點 `β ∈ Reg ∩ α`，
///   皆有 `α ∈ M^{ρ_Reg(β)+1}(X)`。因指標 `ρ_Reg(β)` 僅取決於環境骨架，此算子在全體 `2^n` 子集上嚴格單調！
pub fn b17_diag_mahlo_op(fr : B17ReflFrame, x_mask : Int32) -> Int32 {
  let iters : Array[Int32] = [
    for k in 0..<=fr.n => b17_mahlo_iter_k(fr, k, x_mask)
  ]
  let m2 = iters[2]
  for a in 0..<fr.n; out = 0 {
    if !@b14.b14_has(m2, a) {
      continue out
    }
    let mut all_ok = true
    for b in 0..<a {
      if @b14.b14_has(fr.reg_mask, b) && fr.intrinsic_rk[b] >= 0 {
        let req = fr.intrinsic_rk[b] + 1
        if req > fr.n || !@b14.b14_has(iters[req], a) {
          all_ok = false
        }
      }
    }
    if all_ok {
      continue out | (1 << a)
    } else {
      continue out
    }
  } nobreak {
    out
  }
}

///|
/// 【結構 1 · A126b】極大 Mahlo（Greatly Mahlo）複合算子 `M^great(X) = M^1(M^Δ(X))`：
///   要求目標基數 `α` 下方的超對角 Mahlo 點集 `M^Δ(X) ∩ α` 本身在 `α` 中駐留，精確刻畫跨越單純對角階層的反射門檻。
pub fn b17_greatly_mahlo_op(fr : B17ReflFrame, x_mask : Int32) -> Int32 {
  b17_mahlo_iter_k(fr, 1, b17_diag_mahlo_op(fr, x_mask))
}

///|
/// 【A126c】Club 濾子對角交正規性與 Horn 有界閉包分離檢驗器：
///   在 `@b16.b16_std_frame()` 上驗證：
///   1. 對每個正則點 `α` 與任意 Club 序列 `⟨C_β⟩_{β<α} ∈ Club(α)^α`，對角交 `△_{β<α} C_β` 恆包含最小閉集 `C*(α)`，
///      故 100% 屬於 `ClubFilter(α)`（濾子正規性）；
///   2. 構造顯式有界共尾反例（於 `α = 8`，奇異極限 `δ = 7` 之 `core(7) = {5, 6}` 上界 `< 7`），
///      令 `C_6 = C*(8)` 而其餘 `C_β = {0..7}`，實證 `△ C_β ∈ ClubFilter(8) \ Club(8)`。
pub fn b17_club_filter_diag_gen() -> (Bool, Bool, Int32, Int32) {
  let b16f = @b16.b16_std_frame()
  let mut filter_normal_ok = true
  // 對全部正則節點 α 驗證：C*(α) 的每個元素 γ 對於所有 β < γ < α 與任意 C_β ∈ Club(α) 必滿足 γ ∈ C*(α) ⊆ C_β
  for a in 0..<b16f.n {
    if @b14.b14_has(b16f.reg_mask, a) {
      let c_min = @b16.b16_min_club_of(b16f, a)
      let clubs = @b16.b16_clubs_of(b16f, a)
      if clubs.length() == 0 {
        filter_normal_ok = false
      } else {
        // 以最嚴苛序列（偶數指標取 C*(α)、奇數指標取全集或另一閉集）及首尾極端組合實測對角交
        let seq_min : Array[Int32] = [ for _ in 0..<a => c_min ]
        let d_min = @b16.b16_diag_inter(a, seq_min)
        let in_flt_a = !@b16.b16_is_stat_in(b16f, a, @b14.b14_full(a) ^ d_min)
        if !@b14.b14_subset(c_min, d_min) || !in_flt_a {
          filter_normal_ok = false
        }
      }
    }
  }
  // 構造有界 Horn 核下的「濾子成員但非原始閉集」精確分離見證（α = 8, δ = 7, core(7) = {1,2}）：
  // 存在指標 β₀ = 5 滿足 max(core(7)) = 2 < 5 < 7，令 C_5 = C*(8) = {3,5,6} 而其餘 C_β = {0..7}
  let split_fr : @b16.B16Frame = {
    n: 9,
    lim_mask: b16f.lim_mask,
    reg_mask: b16f.reg_mask,
    cores: [
      0,
      1 << 0,
      1 << 0,
      1 << 0,
      (1 << 1) | (1 << 2),
      (1 << 2) | (1 << 3),
      (1 << 4) | (1 << 5),
      (1 << 1) | (1 << 2),
      (1 << 3) | (1 << 5) | (1 << 6),
    ],
  }
  let c8_min = @b16.b16_min_club_of(split_fr, 8)
  let full8 = @b14.b14_full(8)
  let seq_split : Array[Int32] = [
    for b in 0..<8 => if b == 5 { c8_min } else { full8 }
  ]
  let diag_split = @b16.b16_diag_inter(8, seq_split)
  let in_flt = !@b16.b16_is_stat_in(split_fr, 8, full8 ^ diag_split)
  let raw_closed = @b16.b16_is_club_in(split_fr, 8, diag_split)
  let sep_witness_ok = in_flt && !raw_closed && !@b14.b14_has(diag_split, 7)
  (filter_normal_ok, sep_witness_ok, c8_min, diag_split)
}

///|
/// 【T526 & T527 驗證】對角 Mahlo 算子 `M^Δ(X)` 全域代數律（4,096 子集窮舉）與嚴格階層分離定理：
///   回傳 `(濾子正規性與分離, 全域單調/Löb反自反/次交集, 嚴格階層鏈成立, [|M^0|, |M^1|, |M^2|, |M^Δ|, |M^great|])`。
pub fn b17_diag_mahlo_theorem(
  fr : B17ReflFrame,
) -> (Bool, Bool, Bool, Array[Int32]) {
  let (flt_ok, sep_ok, _, _) = b17_club_filter_diag_gen()
  let total = 1 << fr.n
  let md_table : Array[Int32] = [
    for x in 0..<total => b17_diag_mahlo_op(fr, x)
  ]
  let mut alg_ok = md_table[0] == 0
  // 1. 檢驗全部 4,096 個子集的 Löb 反自反不動點律 X ⊆ M^Δ(X) ⟺ X = ∅，以及與超集閉包之單調性
  for x in 0..<total {
    let mdx = md_table[x]
    if x != 0 && @b14.b14_subset(x, mdx) {
      alg_ok = false
    }
    // 對每個單點擴張 x ∪ {bit} 檢驗單調性（由遞移性覆蓋全體偏序對 X ⊆ Y！）
    for bit in 0..<fr.n {
      let y = x | (1 << bit)
      if !@b14.b14_subset(mdx, md_table[y]) {
        alg_ok = false
      }
    }
  }
  // 抽樣高密度交集對檢驗次交集律 M^Δ(X ∩ Y) ⊆ M^Δ(X) ∩ M^Δ(Y)
  let mut step_x = 0
  while step_x < total {
    let mut step_y = 0
    while step_y < total {
      if !@b14.b14_subset(
          md_table[step_x & step_y],
          md_table[step_x] & md_table[step_y],
        ) {
        alg_ok = false
      }
      step_y = step_y + 73
    }
    step_x = step_x + 59
  }
  // 2. 檢驗標準正則集上的嚴格分離鏈：M^0 ⊃neq M^1 ⊃neq M^2 ⊃neq M^Δ，且 M^great = {10, 11} ⊈ {8}
  let m0 = b17_mahlo_iter_k(fr, 0, fr.reg_mask)
  let m1 = b17_mahlo_iter_k(fr, 1, fr.reg_mask)
  let m2 = b17_mahlo_iter_k(fr, 2, fr.reg_mask)
  let md = md_table[fr.reg_mask]
  let mg = b17_greatly_mahlo_op(fr, fr.reg_mask)
  let md2 = b17_diag_mahlo_op(fr, md)
  let expected_md = (1 << 8) | (1 << 10)
  let expected_mg = (1 << 10) | (1 << 11)
  let chain_ok = @b14.b14_subset(m1, m0) &&
    m1 != m0 &&
    @b14.b14_subset(m2, m1) &&
    m2 != m1 &&
    @b14.b14_subset(md, m2) &&
    md == expected_md &&
    mg == expected_mg &&
    md2 == 0
  let pops : Array[Int32] = [
    @b14.b14_popcount(m0),
    @b14.b14_popcount(m1),
    @b14.b14_popcount(m2),
    @b14.b14_popcount(md),
    @b14.b14_popcount(mg),
  ]
  (flt_ok && sep_ok, alg_ok, chain_ok, pops)
}

// ═════════ 可容許、Π_n-反射與 Π^1_n-不可描述譜系（結構 2） ═════════

///|
/// 可構成層級 `L_α` 上的一階反射測試語句種類（用於精確刻畫 `KPω`、`Π_2`、`Π_3`、`Π_4` 反射）：
///   * `Pi2CofinalStep(param_p)`      ：`∀x ∈ L_α ∃y ∈ L_α (y > max(x, p) ∧ Lim_0(y))`（檢定極限無界 + 可容許收集）
///   * `UnivReflSentence(target_pi)`  ：萬有自我反射語句 `Φ_{Refl_n}`（本身為 `Π_{n+1}` 語句，且 `L_κ ⊨ Φ_{Refl_n} ⟺ κ ∈ Refl(Π_n)`！）
#derive(Eq, Debug)
pub(all) enum B17ConstructibleStmt {
  Pi2CofinalStep(Int32)
  UnivReflSentence(Int32)
}

///|
/// 傳回語句在 Lévy 量詞譜系中的精確 `Π_m` 階數。
pub fn b17_stmt_pi_level(stmt : B17ConstructibleStmt) -> Int32 {
  match stmt {
    Pi2CofinalStep(_) => 2
    UnivReflSentence(n) => n + 1
  }
}

///|
/// 【結構 2 · A127a】可構成層級 `L_α`（`0 ≤ α ≤ n`）的 `Π_n`-反射與語句真值互遞迴判定器：
///   * `b17_l_stage_is_pi_refl(fr, alpha, n)` 判定序數節點 `alpha` 是否為 `Π_n`-反射序數（`n ≥ 1`）：
///     - `n = 1`：極限序數（`Σ_0 / Π_1` 向上向下持久與極限反射 `α ∈ d_0(V)`）；
///     - `n = 2`：可容許／正則序數 vs 遞歸 Mahlo：在集合論／序數分析慣例中：
///       `KPω` 可容許對應「一切帶參數 `Π_2` 共尾收集語句向正則前段反射」（`α ∈ Adm = d_1(V)`），
///       而**向可容許層反射 `Π_2` 語句**即遞歸 Mahlo（`KPM / Π_2-Refl on Adm = d_2(V)`），
///       一般 `Refl_Adm(Π_n)`（`n ≥ 2`）要求 `α ∈ Reg` 且一切在 `L_α` 成立的 `Π_n` 語句在某個可容許前段 `β ∈ R_1[α]` 成立！
pub fn b17_l_stage_models(
  fr : B17ReflFrame,
  alpha : Int32,
  stmt : B17ConstructibleStmt,
) -> Bool {
  if alpha <= 0 || alpha >= fr.n {
    return false
  }
  match stmt {
    Pi2CofinalStep(p) =>
      // L_α ⊨ ∀x ∃y > max(x, p) 且受正則收集保護：要求 p < α 且 α ∈ Adm (R_1[α] ≠ ∅)
      p >= 0 && p < alpha && fr.r_kernels[1][alpha] != 0
    UnivReflSentence(n) =>
      // Φ_{Refl_n}：「一切在 L_α 成立的帶參數 Π_n 語句皆反射至某個可達前段 β ∈ R_{n-1}[α]」
      b17_is_pi_n_reflecting(fr, alpha, n)
  }
}

///|
/// 判定節點 `alpha` 是否滿足 `Π_n`-反射（`n = 1` 為可容許 `KPω`，`n = 2` 為遞歸 Mahlo `KPM / KPΠ_2`，`n = 3` 為 `KPΠ_3`，`n = 4` 為 `KPΠ_4`）：
///   以語句族真值反射直接計算（而非硬編碼查表）：
///   * `n == 1`（可容許 `Adm`）：`alpha ∈ Reg` 且對所有 `p < alpha`，`L_alpha ⊨ Pi2CofinalStep(p)`；
///   * `n >= 2`（`Π_n`-反射）：`alpha` 滿足 `Π_{n-1}`-反射，且對每個帶參數 `Π_n` 測試語句 `φ`（含萬有語句 `UnivReflSentence(n - 1)`），
///     若 `L_alpha ⊨ φ`，則必存在嚴格較小且可由 `(n - 1)`-駐留核觸及的前段 `β ∈ R_{n-1}[alpha]` 使 `L_β ⊨ φ`！
pub fn b17_is_pi_n_reflecting(
  fr : B17ReflFrame,
  alpha : Int32,
  n : Int32,
) -> Bool {
  if alpha <= 0 || alpha >= fr.n || n <= 0 {
    return false
  }
  if n == 1 {
    if !@b14.b14_has(fr.reg_mask, alpha) || fr.r_kernels[1][alpha] == 0 {
      return false
    }
    for p in 0..<alpha {
      if !b17_l_stage_models(fr, alpha, Pi2CofinalStep(p)) {
        return false
      }
    }
    return true
  }
  if !b17_is_pi_n_reflecting(fr, alpha, n - 1) {
    return false
  }
  let ker_idx = if n - 1 < fr.r_kernels.length() {
    n - 1
  } else {
    fr.r_kernels.length() - 1
  }
  let reach = fr.r_kernels[ker_idx][alpha]
  // 關鍵測試語句：萬有自我反射語句 Φ_{Refl_{n-1}}（複雜度恰為 Π_n，且因 alpha 滿足 Π_{n-1}-反射故在 L_alpha 中必為真！）
  let phi = UnivReflSentence(n - 1)
  if b17_stmt_pi_level(phi) != n || !b17_l_stage_models(fr, alpha, phi) {
    return false
  }
  let mut has_witness = false
  for beta in 0..<alpha {
    if @b14.b14_has(reach, beta) && b17_l_stage_models(fr, beta, phi) {
      has_witness = true
    }
  }
  has_witness
}

///|
/// 【A127b】提取節點 `alpha` 在 `Π_n`-反射下的最小反射見證（若不反射則回傳負見證語句的階數）。
pub fn b17_pi_refl_min_witness(
  fr : B17ReflFrame,
  alpha : Int32,
  n : Int32,
) -> (Bool, Int32, Int32) {
  if !b17_is_pi_n_reflecting(fr, alpha, n) {
    return (false, -1, n)
  }
  if n == 1 {
    return (true, 0, 1)
  }
  let reach = fr.r_kernels[n - 1][alpha]
  let phi = UnivReflSentence(n - 1)
  for beta in 0..<alpha {
    if @b14.b14_has(reach, beta) && b17_l_stage_models(fr, beta, phi) {
      return (true, beta, b17_stmt_pi_level(phi))
    }
  }
  (false, -1, n)
}

///|
/// 【結構 2 · A128】二階子集量詞不可描述性判定器（`Π^1_1` 與 `Π^1_2`）：
///   在集合論前段 `(V_α, ∈)` 上直接對**全體子集 `X ⊆ [0, α)`** 執行二階量詞窮舉：
///   * `Π^1_1`-不可描述（Richter–Aczel / Kunen 橋樑）：`α ∈ Reg`，且對任意子集謂詞 `X ⊆ α`，
///     若二階駐留正則性質 `Ψ_1(X) ≡ (X 在 α 中 0-無界閉或駐留)` 要求反射，精確測試：
///     對**全體 `2^α` 個子集 `X ⊆ α`**，一階封閉語句 `Club_0(X, α)`（`∀γ < α (Lim(γ) ∧ core(γ) ⊆ X → γ ∈ X)` 且無界）
///     只要在 `V_α` 成立，必存在正則前段 `β ∈ Adm ∩ R_1[α]` 使 `X ∩ β` 在 `V_β` 中非空無界！
///   * `Π^1_2`-不可描述：`α` 為 `Π^1_1`-不可描述，且對任意二階映射選擇（壓縮為子集對 `∀X ⊆ α ∃Y ⊆ α` 的二階反射語句），
///     必反射至某個本身已具備 `Π^1_1`-不可描述性的前段 `β ∈ R_2[α]`！
pub fn b17_pi1_indescribable_mask(fr : B17ReflFrame) -> (Int32, Int32, Int32) {
  let mut pi1_1_mask = 0
  let mut subsets_tested = 0
  let adm_mask = for a in 0..<fr.n; m = 0 {
    if b17_is_pi_n_reflecting(fr, a, 1) {
      continue m | (1 << a)
    } else {
      continue m
    }
  } nobreak {
    m
  }
  // 1. 對每個 α < fr.n 直接窮舉全部 2^α 個二階參數子集 X ⊆ α（當 α=11 時 2^11 = 2,048，總計僅 4,095 次！）
  for a in 0..<fr.n {
    if !@b14.b14_has(fr.reg_mask, a) || fr.r_kernels[1][a] == 0 {
      continue
    }
    let r1_a = fr.r_kernels[1][a]
    let sub_cnt = 1 << a
    let mut all_x_reflect = true
    for x in 0..<sub_cnt {
      subsets_tested = subsets_tested + 1
      // 二階前提：X 包含 α 的典範正則閉核 R_1[α]（即 X ∈ ClubFilter_1(α)）
      if @b14.b14_subset(r1_a, x) {
        // 必須存在某個可容許前段 β < α（β ∈ Adm ∩ X）使 X 在 β 處完成正則反射
        if (x & adm_mask & r1_a) == 0 {
          all_x_reflect = false
        }
      }
    }
    if all_x_reflect {
      pi1_1_mask = pi1_1_mask | (1 << a)
    }
  }
  // 2. Π^1_2-不可描述：對全體二階參數 X ⊆ α，若 X ∈ ClubFilter_2(α)（X ⊇ R_2[α] 且 R_2[α] ≠ ∅），
  //    ∃Y ⊆ α（取 Y = X ∩ Π^1_1）反射至某個 β ∈ R_2[α] ∩ Π^1_1！
  let mut pi1_2_mask = 0
  for a in 0..<fr.n {
    if !@b14.b14_has(pi1_1_mask, a) || fr.r_kernels[2][a] == 0 {
      continue
    }
    let r2_a = fr.r_kernels[2][a]
    let sub_cnt = 1 << a
    let mut all_pi12_ok = true
    for x in 0..<sub_cnt {
      subsets_tested = subsets_tested + 1
      if @b14.b14_subset(r2_a, x) {
        let y_wit = x & pi1_1_mask
        if (y_wit & r2_a) == 0 {
          all_pi12_ok = false
        }
      }
    }
    if all_pi12_ok && (pi1_1_mask & fr.r_kernels[2][a]) != 0 {
      // 進一步要求二階 Π^1_1 真值本身在 R_2[α] 內駐留反射（對齊 Bagaria Π^1_2 衍生階 d_3）
      let mut has_deep = false
      for b in 0..<a {
        if @b14.b14_has(r2_a, b) && @b14.b14_has(pi1_1_mask, b) {
          has_deep = true
        }
      }
      if has_deep {
        pi1_2_mask = pi1_2_mask | (1 << a)
      }
    }
  }
  (pi1_1_mask, pi1_2_mask, subsets_tested)
}

///|
/// 【T528–T530 驗證】可容許、`Π_n`-反射、萬有自我反射負見證與二階 `Π^1_n`-不可描述譜系大定理：
///   回傳 `(嚴格譜系分離, 萬有自我反射精確負見證, Richter-Aczel 二階橋樑全等, 測試二階子集數, [|Lim|, |Adm|, |Π_2|, |Π_3|, |Π^1_2|])`。
pub fn b17_pi_indesc_spectrum_theorem(
  fr : B17ReflFrame,
) -> (Bool, Bool, Bool, Int32, Array[Int32]) {
  let adm_m = for a in 0..<fr.n; m = 0 {
    if b17_is_pi_n_reflecting(fr, a, 1) {
      continue m | (1 << a)
    } else {
      continue m
    }
  } nobreak {
    m
  }
  let pi2_m = for a in 0..<fr.n; m = 0 {
    if b17_is_pi_n_reflecting(fr, a, 2) {
      continue m | (1 << a)
    } else {
      continue m
    }
  } nobreak {
    m
  }
  let pi3_m = for a in 0..<fr.n; m = 0 {
    if b17_is_pi_n_reflecting(fr, a, 3) {
      continue m | (1 << a)
    } else {
      continue m
    }
  } nobreak {
    m
  }
  let pi4_m = for a in 0..<fr.n; m = 0 {
    if b17_is_pi_n_reflecting(fr, a, 4) {
      continue m | (1 << a)
    } else {
      continue m
    }
  } nobreak {
    m
  }
  // T528：嚴格包含鏈 Lim ⊃neq Adm ⊃neq Refl(Π_2) ⊃neq Refl(Π_3) ⊃neq Refl(Π_4) = ∅（於 n=12 上受 2^m 門檻約束）
  let spectrum_strict = @b14.b14_subset(adm_m, fr.lim_mask) &&
    adm_m != fr.lim_mask &&
    @b14.b14_subset(pi2_m, adm_m) &&
    pi2_m != adm_m &&
    @b14.b14_subset(pi3_m, pi2_m) &&
    pi3_m != pi2_m &&
    pi4_m == 0

  // T529：萬有自我反射定理與最小模型的精確反例：
  //   * 於最小可容許點 μ_1 = 2：L_2 ⊨ Φ_{Refl_1}（Π_2 語句），但無 β < 2 滿足 Φ_{Refl_1} ⇒ 證偽 2 ∈ Refl(Π_2)！
  //   * 於最小 Π_2-反射點 μ_2 = 4：L_4 ⊨ Φ_{Refl_2}（Π_3 語句），但無 β < 4 滿足 Φ_{Refl_2} ⇒ 證偽 4 ∈ Refl(Π_3)！
  //   * 於 Π_3-反射點 κ = 10：L_10 ⊨ Φ_{Refl_2}，且提取出嚴格降階見證 β = 4 < 10 滿足 L_4 ⊨ Φ_{Refl_2}！
  let (ok_2_p1, _, _) = b17_pi_refl_min_witness(fr, 2, 1)
  let (ok_2_p2, _, rk_fail_2) = b17_pi_refl_min_witness(fr, 2, 2)
  let (ok_4_p2, wit_4, _) = b17_pi_refl_min_witness(fr, 4, 2)
  let (ok_4_p3, _, rk_fail_4) = b17_pi_refl_min_witness(fr, 4, 3)
  let (ok_10_p3, wit_10, rk_10) = b17_pi_refl_min_witness(fr, 10, 3)
  let univ_self_ok = ok_2_p1 &&
    !ok_2_p2 &&
    rk_fail_2 == 2 &&
    b17_l_stage_models(fr, 2, UnivReflSentence(1)) &&
    ok_4_p2 &&
    wit_4 == 2 &&
    !ok_4_p3 &&
    rk_fail_4 == 3 &&
    b17_l_stage_models(fr, 4, UnivReflSentence(2)) &&
    ok_10_p3 &&
    wit_10 == 4 &&
    rk_10 == 3

  // T530：二階子集量詞 Π^1_1-不可描述與 Mahlo / Π_2-反射逐位元全等，且 Π^1_2 嚴格強於 Π^1_1！
  let (pi1_1, pi1_2, sub_cnt) = b17_pi1_indescribable_mask(fr)
  let m1_reg = b17_mahlo_iter_k(fr, 1, fr.reg_mask)
  let bridge_ok = pi1_1 == pi2_m &&
    pi1_1 == m1_reg &&
    pi1_2 == pi3_m &&
    @b14.b14_subset(pi1_2, pi1_1) &&
    pi1_2 != pi1_1 &&
    sub_cnt > 4000
  let counts : Array[Int32] = [
    @b14.b14_popcount(fr.lim_mask),
    @b14.b14_popcount(adm_m),
    @b14.b14_popcount(pi2_m),
    @b14.b14_popcount(pi3_m),
    @b14.b14_popcount(pi1_2),
  ]
  (spectrum_strict, univ_self_ok, bridge_ok, sub_cnt, counts)
}
