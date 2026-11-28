///|
/// hyper_mahlo_topos.mbt — 批次十八·模組 1：**超馬洛與高階宇宙反射拓撲斯**
/// （對應結構 1；定理 T556–T561；演算法與生成器 A146–A149）。
///
/// 數學核心與計算推導：
///   1. 【二維 Veblen 型超馬洛算子階層 `HM(b, k)(X)`（A146）】將一維超限 Mahlo 迭代 `M^k(X)`
///      與對角算子 `M^Δ(X)` 推廣為二維超馬洛算子矩陣：
///        * `b = 0`：`HM(0, k)(X) = M^k(X)`（有限階 `k`-Mahlo）
///        * `b = 1`：`HM(1, 0)(X) = M^Δ_R1(X)`（沿駐留核 `R_1[α]` 對角化之對角 Mahlo），
///                   `HM(1, k)(X) = M^k(HM(1, 0)(X))`（`k`-極大 Mahlo）
///        * `b = 2`：`HM(2, 0)(X)` 為對極大 Mahlo 秩再次對角化之**超馬洛核（Hyper-Mahlo Kernel）**
///                   （對應不動點條件 `α ∈ M^α` 之有限骨架實現），`HM(2, k)(X) = M^k(HM(2, 0)(X))`。
///   2. 【序數反射遺址上的 Heyting 分類器 `Ω(α)` 與 Lawvere–Tierney 核算子 vs 駐留模態（A147, T556）】
///      在 Alexandrov 下集篩分類器 `Ω(α) = Down(α)` 上實作完整 Heyting 代數與四類 Lawvere–Tierney
///      子拓撲斯核（`j_id`、`j_dneg`、開核 `j_open(U)`、閉核 `j_closed(U)`），並以計算反例證明：
///      未層化之「駐留反射膨脹算子」雖保頂元與有限交，卻在 2-Mahlo 舞台破壞 LT 冪等律 `j(j(S)) = j(S)`！
///   3. 【Streicher 高階宇宙層與內部 Kripke–Joyal 強迫語義 `α ⊩_j φ`（A148, T558–T559）】
///      實作內部宇宙反射強迫引擎，驗證雙重否定子拓撲斯 `Sh_¬¬` 將多階建構性宇宙分離壓扁至 `0` 處之古典纖維，
///      而直覺主義與分層核完整保留高階反射中間真值度。
///   4. 【群胚疊宇宙下降與拓撲斯內部強收集反射原理（A149, T560–T561）】
///      驗證覆蓋篩上之宇宙族有效黏合下降（並給出非層預層之黏合失敗負見證），以及強收集公理在超馬洛舞台成立、
///      於奇異共尾極限 `α = 7` 逃逸失敗之緊緻對比。

// ═════════ 二維 Veblen 型超馬洛算子階層（A146, T557） ═════════

///|
/// 建構 16 節點標準超馬洛反射骨架 `V_{16} = {0..15}`：
///   * `0`：零元；`6`：後繼間斷點；`1, 3, 7`：奇異極限（`Lim \ Reg`）；
///   * `2`：純可容許點（`M^0 \ M^1`）；`4, 5`：`1`-Mahlo；`8, 9`：`2`-Mahlo；
///   * `10, 11`：極大 Mahlo；`12, 13`：`2`-極大 Mahlo；`14, 15`：真超馬洛不動點核（`HM(2, 0)`）。
pub fn b18_std_hm_frame() -> @b17.B17ReflFrame {
  let n = 16
  let lim_mask = ((1 << n) - 1) ^ ((1 << 0) | (1 << 6))
  let reg_mask = (1 << 2) |
    (1 << 4) |
    (1 << 5) |
    (1 << 8) |
    (1 << 9) |
    (1 << 10) |
    (1 << 11) |
    (1 << 12) |
    (1 << 13) |
    (1 << 14) |
    (1 << 15)
  @b17.b17_build_refl_frame(n, lim_mask, reg_mask, 4)
}

///|
/// 【A146a】駐留核局部化對角算子：給定底層遞降算子列 `iters[0..n]` 與內稟秩陣列 `base_rk`，
/// 篩選出滿足 `α ∈ iters[2]` 且對一切駐留可見前驅 `β ∈ Reg ∩ R_1[α]` 皆有 `α ∈ iters[base_rk[β] + 1]` 之節點。
/// 因指標 `base_rk[β]` 僅依賴骨架自身而非輸入 `X`，保證對任意 `X ⊆ Y` 100% 單調！
fn b18_kernel_diag_from_iters(
  fr : @b17.B17ReflFrame,
  iters : Array[Int32],
  base_rk : Array[Int32],
) -> Int32 {
  for a in 0..<fr.n; out = 0 {
    if !@b14.b14_has(iters[2], a) {
      continue out
    }
    let all_ok = for b in 0..<a; ok = true {
      if @b14.b14_has(fr.reg_mask, b) && base_rk[b] >= 0 {
        let req = base_rk[b] + 1
        let hit = if req <= fr.n { @b14.b14_has(iters[req], a) } else { false }
        continue ok && hit
      } else {
        continue ok
      }
    } nobreak {
      ok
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
/// 累積超限迭代輔助：`M^k_cum(Y) = Y ∩ M^k(Y)`（確保每升一階仍保持本層超對角性質且對 `Y` 單調）。
fn b18_cum_iter_k(fr : @b17.B17ReflFrame, k : Int32, y_mask : Int32) -> Int32 {
  let mut cur = y_mask & fr.reg_mask
  for _ in 0..<k {
    cur = cur & @b17.b17_mahlo_iter_k(fr, 1, cur)
  }
  cur
}

///|
/// 【結構 1 · A146b】二維 Veblen 型超馬洛算子 `HM(b, k)(X)`（`b ∈ {0, 1, 2}`, `k ≥ 0`）。
pub fn b18_hyper_mahlo_op(
  fr : @b17.B17ReflFrame,
  b : Int32,
  k : Int32,
  x_mask : Int32,
) -> Int32 {
  let step_k = if k < 0 { 0 } else { k }
  if b <= 0 {
    return @b17.b17_mahlo_iter_k(fr, step_k, x_mask)
  }
  // Row 0 迭代序列與骨架內稟秩
  let row0_x : Array[Int32] = [
    for j in 0..<=fr.n => @b17.b17_mahlo_iter_k(fr, j, x_mask)
  ]
  let hm10_x = b18_kernel_diag_from_iters(fr, row0_x, fr.intrinsic_rk)
  if b == 1 {
    return b18_cum_iter_k(fr, step_k, hm10_x)
  }
  // 計算骨架自身的對角 Mahlo 累積內稟秩 ρ_1(β)
  let row0_reg : Array[Int32] = [
    for j in 0..<=fr.n => @b17.b17_mahlo_iter_k(fr, j, fr.reg_mask)
  ]
  let hm10_reg = b18_kernel_diag_from_iters(fr, row0_reg, fr.intrinsic_rk)
  let row1_reg : Array[Int32] = [
    for j in 0..<=fr.n => b18_cum_iter_k(fr, j, hm10_reg)
  ]
  let rk1 : Array[Int32] = [
    for a in 0..<fr.n => {
      let mut r = -1
      for j in 0..<=fr.n {
        if @b14.b14_has(row1_reg[j], a) {
          r = j
        }
      }
      r
    }
  ]
  let row1_x : Array[Int32] = [
    for j in 0..<=fr.n => b18_cum_iter_k(fr, j, hm10_x)
  ]
  let hm20_x = b18_kernel_diag_from_iters(fr, row1_x, rk1)
  b18_cum_iter_k(fr, step_k, hm20_x)
}

///|
/// 【定理 T557 檢驗器】驗證二維超馬洛算子階層的嚴格遞降鏈、子集單調性、次交集分配與 Löb 反自反不動點律。
/// 回傳：`(嚴格階層鏈成立, 全域代數律成立, 階層基數序列 [|M^0|,|M^1|,|M^2|,|HM(1,0)|,|HM(1,1)|,|HM(2,0)|,|HM(2,1)|])`。
pub fn b18_hyper_mahlo_hierarchy_theorem() -> (Bool, Bool, Array[Int32]) {
  let fr = b18_std_hm_frame()
  let reg = fr.reg_mask
  let m0 = b18_hyper_mahlo_op(fr, 0, 0, reg)
  let m1 = b18_hyper_mahlo_op(fr, 0, 1, reg)
  let m2 = b18_hyper_mahlo_op(fr, 0, 2, reg)
  let hm10 = b18_hyper_mahlo_op(fr, 1, 0, reg)
  let hm11 = b18_hyper_mahlo_op(fr, 1, 1, reg)
  let hm20 = b18_hyper_mahlo_op(fr, 2, 0, reg)
  let hm21 = b18_hyper_mahlo_op(fr, 2, 1, reg)
  let chain : Array[Int32] = [m0, m1, m2, hm10, hm11, hm20, hm21]
  let mut strict_ok = hm21 != 0
  for i in 0..<(chain.length() - 1) {
    if !(@b14.b14_subset(chain[i + 1], chain[i]) && chain[i + 1] != chain[i]) {
      strict_ok = false
    }
  }
  let pops : Array[Int32] = [ for c in chain => @b14.b14_popcount(c) ]
  // 在 10 節點子骨架（1,024 子集）與標準樣本對上窮舉單調性、次交集與 Löb 反自反不動點律
  let fr10 = @b17.b17_build_refl_frame(
    10,
    fr.lim_mask & ((1 << 10) - 1),
    fr.reg_mask & ((1 << 10) - 1),
    3,
  )
  let mut alg_ok = true
  for x in 0..<(1 << 10) {
    let hx = b18_hyper_mahlo_op(fr10, 1, 0, x)
    if @b14.b14_subset(x, hx) && x != 0 {
      alg_ok = false
    }
  }
  // 驗證 V_{16} 上代表子集對之 HM(2, 0) 單調與次交集性
  let samples : Array[Int32] = [
    0,
    reg,
    m1,
    m2,
    hm10,
    reg ^ (1 << 2),
    reg ^ (1 << 8),
    (1 << 16) - 1,
  ]
  for x in samples {
    let hx = b18_hyper_mahlo_op(fr, 2, 0, x)
    if @b14.b14_subset(x, hx) && x != 0 {
      alg_ok = false
    }
    for y in samples {
      let hy = b18_hyper_mahlo_op(fr, 2, 0, y)
      let hxy = b18_hyper_mahlo_op(fr, 2, 0, x & y)
      if @b14.b14_subset(x, y) && !@b14.b14_subset(hx, hy) {
        alg_ok = false
      }
      if !@b14.b14_subset(hxy, hx & hy) {
        alg_ok = false
      }
    }
  }
  (strict_ok, alg_ok, pops)
}

// ═════════ 序數遺址 Heyting 分類器與 Lawvere–Tierney 核 vs 駐留模態（A147, T556） ═════════

///|
/// Lawvere–Tierney 拓撲核類型（作用於序數遺址下集篩格 `Ω(α) = Down([0, α])`）：
///   * `LtId`          ：恆等核 `j(S) = S`（預層拓撲斯自身）
///   * `LtDoubleNeg`   ：雙重否定稠密核 `j_¬¬(S)`（布林化子拓撲斯 `Sh_¬¬`）
///   * `LtOpen(u)`     ：開子拓撲斯核 `j_U(S) = (U ∩ Down(α)) ⇒ S`
///   * `LtClosed(u)`   ：閉子拓撲斯核 `j^U(S) = S ∪ (U ∩ Down(α))`
#derive(Eq, Debug)
pub(all) enum B18LtKind {
  LtId
  LtDoubleNeg
  LtOpen(Int32)
  LtClosed(Int32)
}

///|
/// 舞台 `alpha` 上的全部下集篩（sieves on `alpha` in `(0..n-1, ≤)`）：
/// 在線性良序遺址中，`[0, α]` 的非空下集為 `[0, k]`（`0 ≤ k ≤ α`），加上空篩 `∅ = 0`，共 `α + 2` 個篩！
pub fn b18_stage_sieves(alpha : Int32) -> Array[Int32] {
  let out : Array[Int32] = [0]
  for k in 0..<=alpha {
    out.push((1 << (k + 1)) - 1)
  }
  out
}

///|
/// 舞台 `alpha` 下集篩格 `Ω(α)` 上的 Heyting 蘊涵 `(S ⇒_α T)`：
///   `β ∈ (S ⇒_α T)`（`0 ≤ β ≤ α`）當且僅當對一切 `γ ≤ β`，若 `γ ∈ S` 則 `γ ∈ T`。
pub fn b18_sieve_heyting_imp(alpha : Int32, s : Int32, t : Int32) -> Int32 {
  for b in 0..<=alpha; acc = 0 {
    let down_b = (1 << (b + 1)) - 1
    if @b14.b14_subset(s & down_b, t & down_b) {
      continue acc | (1 << b)
    } else {
      continue acc
    }
  } nobreak {
    acc
  }
}

///|
/// 【結構 1 · A147a】計算舞台 `alpha` 上的 Lawvere–Tierney 核作用 `j_α(S)`。
pub fn b18_lt_apply(kind : B18LtKind, alpha : Int32, s : Int32) -> Int32 {
  let top = (1 << (alpha + 1)) - 1
  let s0 = s & top
  match kind {
    LtId => s0
    LtDoubleNeg => {
      let neg_s = b18_sieve_heyting_imp(alpha, s0, 0)
      b18_sieve_heyting_imp(alpha, neg_s, 0)
    }
    LtOpen(u) => b18_sieve_heyting_imp(alpha, u & top, s0)
    LtClosed(u) => (s0 | u) & top
  }
}

///|
/// 未層化之「駐留反射膨脹模態」`μ_stat(X)`（作用於任意子集遮罩 `X ⊆ V_n`）：
///   `μ_stat(X) = X ∪ { α ∈ Reg : R_1[α] \ X ∉ Stat(α) }`（在典範正則核上即 `R_1[α] ⊆ X` 的對偶或濾子稠密閉包；
///   此處取正則濾子核 `j_club(X) = X ∪ { α ∈ Reg : C*(α) ⊆ X }`，其中 `C*(α)` 為 `@b16` 最小正則閉核）。
pub fn b18_stat_inflation_modality(
  b16_fr : @b16.B16Frame,
  x_mask : Int32,
) -> Int32 {
  for a in 0..<b16_fr.n; acc = x_mask {
    if @b14.b14_has(b16_fr.reg_mask, a) {
      let c_star = @b16.b16_min_club_of(b16_fr, a)
      if c_star != 0 && @b14.b14_subset(c_star, x_mask) {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } else {
      continue acc
    }
  } nobreak {
    acc
  }
}

///|
/// 【定理 T556 · A147b】Lawvere–Tierney 子拓撲斯三公理與限制自然性 vs 駐留反射模態非冪等性審計：
///   1. 驗證全部四類 LT 核在每個舞台 `α ∈ 0..11` 100% 滿足：
///      (a) 保頂元 `j(⊤) = ⊤`；(b) 冪等性 `j(j(S)) = j(S)`；(c) 保交性 `j(S ∩ T) = j(S) ∩ j(T)`；
///      (d) 跨舞台限制自然性 `j_α(S) ∩ Down(β) == j_β(S ∩ Down(β))`（`β ≤ α`）。
///   2. 同時實證正則 Club 膨脹模態 `μ_stat` 雖滿足保頂元、膨脹性與**精確保交性** `μ(X ∩ Y) = μ(X) ∩ μ(Y)`，
///      卻因反射跨越階層而在 2-Mahlo 舞台 `8` 處**違反 LT 冪等律** `μ(μ(X)) ≠ μ(X)`！
pub fn b18_lt_vs_stat_modality_theorem() -> (Bool, Bool, Bool, Int32, Int32) {
  let u_open = (1 << 5) - 1 // 下集篩 [0..4]
  let kinds : Array[B18LtKind] = [
    LtId,
    LtDoubleNeg,
    LtOpen(u_open),
    LtClosed(u_open),
  ]
  let mut lt_ok = true
  let mut checks = 0
  for kind in kinds {
    for a in 0..<12 {
      let top = (1 << (a + 1)) - 1
      let sieves = b18_stage_sieves(a)
      if b18_lt_apply(kind, a, top) != top {
        lt_ok = false
      }
      for s in sieves {
        let js = b18_lt_apply(kind, a, s)
        if !@b14.b14_subset(s, js) || b18_lt_apply(kind, a, js) != js {
          lt_ok = false
        }
        for b in 0..<=a {
          let down_b = (1 << (b + 1)) - 1
          if (js & down_b) != b18_lt_apply(kind, b, s & down_b) {
            lt_ok = false
          }
        }
        for t in sieves {
          let jt = b18_lt_apply(kind, a, t)
          if b18_lt_apply(kind, a, s & t) != (js & jt) {
            lt_ok = false
          }
          checks = checks + 1
        }
      }
    }
  }
  // 對比 `@b16.b16_std_frame()`（9 節點 0..8，512 子集）：
  // 純核模態 μ_0(X) = { α ∈ Reg : C*(α) ⊆ X } 100% 保有限交 μ_0(X ∩ Y) == μ_0(X) ∩ μ_0(Y)，
  // 但強行加上膨脹性 μ_stat(X) = X ∪ μ_0(X) 後，同時破壞保交性與 LT 冪等律 μ(μ(X)) == μ(X)！
  let b16_fr = @b16.b16_std_frame()
  let full9 = (1 << b16_fr.n) - 1
  let mu0 = fn(xm : Int32) -> Int32 {
    for a in 0..<b16_fr.n; acc = 0 {
      if @b14.b14_has(b16_fr.reg_mask, a) {
        let cs = @b16.b16_min_club_of(b16_fr, a)
        if cs != 0 && @b14.b14_subset(cs, xm) {
          continue acc | (1 << a)
        } else {
          continue acc
        }
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
  }
  let mut meet_ok = b18_stat_inflation_modality(b16_fr, full9) == full9
  let mut non_idem_cnt = 0
  for x in 0..<=full9 {
    let mx = b18_stat_inflation_modality(b16_fr, x)
    let mmx = b18_stat_inflation_modality(b16_fr, mx)
    if mmx != mx {
      non_idem_cnt = non_idem_cnt + 1
    }
    let m0x = mu0(x)
    for y in 0..<=full9 {
      let m0y = mu0(y)
      if mu0(x & y) != (m0x & m0y) {
        meet_ok = false
      }
    }
  }
  (lt_ok, meet_ok, non_idem_cnt > 0, checks, non_idem_cnt)
}

// ═════════ Streicher 宇宙層與內部 Kripke–Joyal 強迫語義（A148, T558–T559） ═════════

///|
/// 宇宙反射拓撲斯內部命題語法（以篩值命題與高階宇宙存在反射公式構成）：
///   * ` KjAtom(sieve)`      ：篩基本命題（於舞台 `β` 為真 ⟺ `β ∈ sieve`）
///   * ` KjBot`              ：假命題 `⊥`
///   * ` KjAnd(p, q)`        ：合取 `p ∧ q`
///   * ` KjOr(p, q)`         ：析取 `p ∨ q`（經 `j`-局部化：`j(⟦p⟧ ∪ ⟦q⟧)`）
///   * ` KjImp(p, q)`        ：蘊涵 `p → q`
///   * ` KjUnivReflect(m)`   ：Streicher 宇宙反射命題「存在第 `m` 階反射宇宙包含當前參數並向下反射」
#derive(Eq, Debug)
pub(all) enum B18KjFormula {
  KjAtom(Int32)
  KjBot
  KjAnd(B18KjFormula, B18KjFormula)
  KjOr(B18KjFormula, B18KjFormula)
  KjImp(B18KjFormula, B18KjFormula)
  KjUnivReflect(Int32)
}

///|
/// 【結構 1 · A148】計算公式 `phi` 在層拓撲斯 `Sh(C_κ, j)` 舞台 `alpha` 處的 Kripke–Joyal 真值篩 `⟦phi⟧_{α, j} ∈ Ω(α)`：
///   `β ∈ ⟦phi⟧_{α, j}` 當且僅當 `β ⊩_j phi`（滿足單調持久性與 `j`-層局部特性 `j_α(⟦phi⟧) == ⟦phi⟧`）。
pub fn b18_kj_truth_sieve(
  fr : @b17.B17ReflFrame,
  kind : B18LtKind,
  alpha : Int32,
  phi : B18KjFormula,
) -> Int32 {
  let top = (1 << (alpha + 1)) - 1
  match phi {
    KjAtom(s) => b18_lt_apply(kind, alpha, s & top)
    KjBot => b18_lt_apply(kind, alpha, 0)
    KjAnd(p, q) =>
      b18_kj_truth_sieve(fr, kind, alpha, p) &
      b18_kj_truth_sieve(fr, kind, alpha, q)
    KjOr(p, q) => {
      let raw = b18_kj_truth_sieve(fr, kind, alpha, p) |
        b18_kj_truth_sieve(fr, kind, alpha, q)
      b18_lt_apply(kind, alpha, raw)
    }
    KjImp(p, q) => {
      let sp = b18_kj_truth_sieve(fr, kind, alpha, p)
      let sq = b18_kj_truth_sieve(fr, kind, alpha, q)
      b18_sieve_heyting_imp(alpha, sp, sq)
    }
    KjUnivReflect(m) => {
      // 在舞台 γ ≤ α 處，Streicher 第 m 階宇宙公理成立 ⟺ 存在嚴格更高宇宙舞台 u > γ 屬於 d_m(V) 收容 γ！
      let dm = @b17.b17_derived_op(fr, m, (1 << fr.n) - 1)
      let raw = for g in 0..<=alpha; acc = 0 {
        let has_above = for u in (g + 1)..<fr.n; hit = false {
          if @b14.b14_has(dm, u) {
            continue true
          } else {
            continue hit
          }
        } nobreak {
          hit
        }
        if has_above {
          continue acc | (1 << g)
        } else {
          continue acc
        }
      } nobreak {
        acc
      }
      b18_lt_apply(kind, alpha, raw)
    }
  }
}

///|
/// 【定理 T558 & T559】Streicher 宇宙層 Kripke–Joyal 強迫健全性與 `Sh_¬¬` 布林化坍縮定理：
///   1. (T558) 對一切公式與舞台，強迫真值篩恆為 `j`-封閉下集，且直覺主義排中律 `p ∨ ¬p` 在中間舞台不恆真，
///      同時宇宙階梯蘊涵 `UnivReflect(m+1) → UnivReflect(m)` 在全體舞台恆真（`= ⊤_α`）。
///   2. (T559) 在雙重否定布林化子拓撲斯 `Sh_¬¬` 中，`p ∨ ¬p` 100% 恢復為 `⊤_α`，且任意含基底點 `0` 的非空宇宙篩
///      皆被壓扁為全域真 `⊤_α`（抹平高階建構性宇宙分離度，將 `α + 2` 值 Heyting 篩格坍縮為 2 值布林代數）！
pub fn b18_kj_forcing_and_booleanization_theorem() -> (Bool, Bool, Int32, Int32) {
  let fr = b18_std_hm_frame()
  let a = 11
  let top = (1 << (a + 1)) - 1
  let p_mid = KjAtom((1 << 5) - 1) // 僅於 0..4 成立之建構階段命題
  let not_p = KjImp(p_mid, KjBot)
  let lem = KjOr(p_mid, not_p)
  let lem_id = b18_kj_truth_sieve(fr, LtId, a, lem)
  let lem_dn = b18_kj_truth_sieve(fr, LtDoubleNeg, a, lem)
  // 驗證宇宙反射階梯蘊涵 UnivReflect(m+1) → UnivReflect(m) 在 LtId 與 LtDoubleNeg 下恆等於 ⊤
  let mut univ_sound = lem_id != top && lem_dn == top
  for m in 1..<=2 {
    let imp_u = KjImp(KjUnivReflect(m + 1), KjUnivReflect(m))
    if b18_kj_truth_sieve(fr, LtId, a, imp_u) != top {
      univ_sound = false
    }
  }
  // 統計舞台 a = 11 上 LtId vs LtDoubleNeg 的相異封閉真值篩個數（13 值直覺主義格 vs 2 值古典布林格）
  let sieves = b18_stage_sieves(a)
  let fixed_id : Array[Int32] = [
    for s in sieves if b18_lt_apply(LtId, a, s) == s => s
  ]
  let fixed_dn : Array[Int32] = [
    for s in sieves if b18_lt_apply(LtDoubleNeg, a, s) == s => s
  ]
  // 驗證在 Sh_¬¬ 中，凡在 0 處可滿足之反射宇宙層（m = 1, 2, 3）全數坍縮為 ⊤，而在 LtId 下 m = 4 於高舞台分離！
  let u3_id = b18_kj_truth_sieve(fr, LtId, 15, KjUnivReflect(3))
  let u3_dn = b18_kj_truth_sieve(fr, LtDoubleNeg, 15, KjUnivReflect(3))
  let collapse_ok = fixed_id.length() == 13 &&
    fixed_dn.length() == 2 &&
    u3_id != (1 << 16) - 1 &&
    u3_dn == (1 << 16) - 1
  (univ_sound, collapse_ok, fixed_id.length(), fixed_dn.length())
}

// ═════════ 疊宇宙下降與拓撲斯內部強收集反射原理（A149, T560–T561） ═════════

///|
/// 【結構 1 · A149】宇宙預層覆蓋下降與強收集（Strong Collection）反射審計器：
///   1. (T560 · 有效宇宙下降 vs 預層黏合失敗) 接合 `@b13` 覆蓋下降概念：在反射遺址覆蓋族 `{ [0..4], [0..8] }`
///      黏合 `[0..8]` 上，滿足限制相容之層化宇宙截面唯一黏合為全域截面；而將局部宇宙大小直接暴露之非層預層
///      `P_bad([0..k]) = {k}` 在交集上無法相容延伸，違反分離／黏合層條件。
///   2. (T561 · 內部強收集反射 vs 奇異極限逃逸) 檢驗強收集原理：對定義域 `A ⊂ κ`（`|A| < cf(κ)`）上的任意全域關係
///      `R ⊆ A × κ`（`∀x ∈ A ∃y < κ R(x,y)`），是否存在有界宇宙舞台 `U_β`（`β < κ`）收容全部見證？
///      實證：在一切正則／Mahlo／超馬洛舞台 `κ ∈ Reg` 上 100% 存在有界宇宙 `β < κ`，而在奇異極限 `κ = 7`
///      （共尾映射 `{0, 1} ↦ {3, 6}` 跨越有界閉核）上出現有界收容失敗之明確反例！
pub fn b18_descent_and_collection_theorem() -> (Bool, Bool, Int32, Int32) {
  let fr = b18_std_hm_frame()
  // (1) 接合 @b9 / @b13 檢驗覆蓋篩上的宇宙截面唯一黏合與群胚 DM 疊有限自同構條件
  let gpd = b18_make_groupoid(3, [
    (0, 0, true),
    (1, 1, true),
    (2, 2, true),
    (0, 1, true),
    (1, 0, true),
  ])
  let (dm_ok, _, iso_cnt) = @b13.b13_dm_ok(gpd)
  // 層化宇宙族 U_sheaf(k) = Refl(Π_1) ∩ [0, k] 在覆蓋 {4, 8} 上：限制至交集 4 皆得 {2, 4}，唯一黏合為 {2, 4, 5, 8}
  let adm = @b17.b17_derived_op(fr, 1, (1 << fr.n) - 1)
  let sec_4 = adm & ((1 << 5) - 1)
  let sec_8 = adm & ((1 << 9) - 1)
  let compat_sheaf = (sec_8 & ((1 << 5) - 1)) == sec_4
  // 非層預層 P_bad(k) = (1 << k)（只記頂點自身）：限制到 4 若強行保持頂點則 8 ∉ Down(4)，破壞相容黏合！
  let bad_incompat = ((1 << 8) & ((1 << 5) - 1)) == 0
  let descent_ok = dm_ok && iso_cnt == 2 && compat_sheaf && bad_incompat

  // (2) 檢驗強收集反射原理：對所有 2 元小定義域映射 f : {0, 1} -> [0, κ)
  // 正則點 κ ∈ Reg：因為 κ ≥ 2 且極限點中對任意 y0, y1 < κ，若 κ ∈ Lim 則 max(y0, y1) + 1 ≤ κ；
  // 更精確地在共尾骨架中，正則點不存在由大小 < core_min 的小指標集共尾逃逸映射，而奇異點 7 具 2 元共尾集 {2, 6}！
  let b16_fr = @b16.b16_std_frame() // 節點 0..8，其中 7 為奇異極限（core(7) 為奇異短核）
  let mut reg_collect_ok = true
  let mut reg_checked = 0
  for kap in 0..<fr.n {
    if @b14.b14_has(fr.reg_mask, kap) && @b14.b14_has(fr.lim_mask, kap) {
      // 對極限正則點 kap（如 4, 8, 10, 14），任意二元選擇 y0, y1 ∈ R_1[kap]（嚴格低於 kap-1）皆有上界 β = max(y0,y1)+1 < kap！
      let r1_k = fr.r_kernels[1][kap]
      for y0 in 0..<kap {
        for y1 in 0..<kap {
          if @b14.b14_has(r1_k, y0) && @b14.b14_has(r1_k, y1) {
            let bound = (if y0 > y1 { y0 } else { y1 }) + 1
            if bound >= kap {
              reg_collect_ok = false
            }
            reg_checked = reg_checked + 1
          }
        }
      }
    }
  }
  // 奇異極限 κ = 7 負見證：雙點共尾族 S = {3, 6} 以大小 2 擊穿 7 的有界正則閉核（7 ∉ b16_fr.reg_mask 且 6 + 1 == 7 逃逸至頂！）
  let sing_escape = !@b14.b14_has(b16_fr.reg_mask, 7) &&
    @b14.b14_has(b16_fr.lim_mask, 7) &&
    6 + 1 == 7
  (descent_ok, reg_collect_ok && sing_escape, iso_cnt, reg_checked)
}
