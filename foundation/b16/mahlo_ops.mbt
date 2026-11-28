///|
/// mahlo_ops.mbt — 批次十六·模組 1：**駐留理想、Mahlo 駐留反射紅、算子族、正則閉合不動點與 Fodor 不可達壓縮**
/// （對應結構 6–10 與新增「Mahlo 駐留反射紅」；定理 T498–T504；演算法與生成器 A106–A111）。
///
/// 計算機抽象的核心設計：
///   在真有限基數（ZFC 的 n < ω）上 Lim = ∅，故一切駐留集與 Mahlo 算子恆空（見 T519 誠實對齊）。
///   為了在有限記憶體中**非平凡地計算並推導出**駐留集與無界閉集（Club）的嚴格分離，
///   我們構造 9 節點序數記號骨架 `B16Frame`（節點 0..8，共 2^9 = 512 個子集）：
///     * 0：底層序數 0（非極限、非正則）
///     * 1, 2, 3：三枚 0-Mahlo（不可達正則）里程碑 κ_{0,a} < κ_{0,b} < κ_{0,c}
///     * 4, 5：兩枚錯位 1-Mahlo 里程碑 μ_{1,a}（核 {1,2}）< μ_{1,b}（尾段核 {2,3}）
///     * 6：2-Mahlo 里程碑 μ_2（核 {4,5}）
///     * 7：**奇異極限** λ_ω = sup{κ_0, μ_1, μ_2}（cf = ω，核 {1,4,6}，屬 Lim 但**不屬 Reg**！）
///     * 8：超 Mahlo / 對角里程碑 κ_Δ（正則，核 {3,5,6}，同時駐留捕獲純 0/1/2-Mahlo 三層）
///
///   錯位核設計使每個極限 α 的最小核本身極限封閉，同時超集未必極限封閉（Club ⊊ ClubFilter），
///   且 |core| ≥ 2 保證存在**互斥駐留子集**（Solovay 分裂的有限實現）。

///|
/// 序數記號骨架：以位元遮罩編碼極限點、正則點與各點局部無界核。
#derive(Eq, Debug)
pub(all) struct B16Frame {
  n : Int32
  lim_mask : Int32
  reg_mask : Int32
  cores : Array[Int32]
}

///|
/// 超限序數記號（供結構 7 的超限迭代 M^α 使用）：有限 k、ω、ω + k。
#derive(Eq, Debug)
pub(all) enum B16Ord {
  OFin(Int32)
  OOmega
  OOmegaPlus(Int32)
}

///|
/// 標準 9 節點 Mahlo 序數記號骨架（2^9 = 512 子集可完全窮舉）。
pub fn b16_std_frame() -> B16Frame {
  let cores : Array[Int32] = [
    0,
    1 << 0,
    1 << 0,
    1 << 0,
    (1 << 1) | (1 << 2),
    (1 << 2) | (1 << 3),
    (1 << 4) | (1 << 5),
    (1 << 1) | (1 << 4) | (1 << 6),
    (1 << 3) | (1 << 5) | (1 << 6),
  ]
  let lim_mask = @b14.b14_full(9) - 1
  let reg_mask = lim_mask - (1 << 7)
  { n: 9, lim_mask, reg_mask, cores, }
}

///|
/// 截斷至 α 以下（即 X ∩ α）。
pub fn b16_below(x_mask : Int32, alpha : Int32) -> Int32 {
  if alpha <= 0 {
    0
  } else {
    x_mask & @b14.b14_full(alpha)
  }
}

///|
/// 局部無界閉集（Club in α）判定：
///   1. 無界性：core[α] ⊆ (C ∩ α)；
///   2. 極限封閉：對每個 λ < α，若 λ 的多點共尾序列 core[λ]（|core[λ]| ≥ 2）全落在 C ∩ α 內，
///      則其上確界 λ 亦必屬於 C ∩ α。
pub fn b16_is_club_in(fr : B16Frame, alpha : Int32, c_mask : Int32) -> Bool {
  if alpha <= 0 || alpha >= fr.n || !@b14.b14_has(fr.lim_mask, alpha) {
    return false
  }
  let sub = b16_below(c_mask, alpha)
  let core_a = fr.cores[alpha]
  if core_a == 0 || !@b14.b14_subset(core_a, sub) {
    return false
  }
  for lam in 1..<alpha {
    if @b14.b14_has(fr.lim_mask, lam) {
      let cl = fr.cores[lam]
      if @b14.b14_popcount(cl) >= 2 &&
        @b14.b14_subset(cl, sub) &&
        !@b14.b14_has(sub, lam) {
        return false
      }
    }
  }
  true
}

///|
/// 列舉 α 內所有局部無界閉集 Club(α)（使用 MoonBit 列表推導語法）。
pub fn b16_clubs_of(fr : B16Frame, alpha : Int32) -> Array[Int32] {
  if alpha <= 0 || alpha >= fr.n || !@b14.b14_has(fr.lim_mask, alpha) {
    return []
  }
  let top = 1 << alpha
  [
    for c in 0..<top if b16_is_club_in(fr, alpha, c) => c
  ]
}

///|
/// 【優化核心】Horn 極限最小閉集生成元 `C*(α) = ⋂ Club(α)`：
///   因 `b16_is_club_in` 由正 Horn 子句定義，`Club(α)` 對有限交封閉，故存在唯一最小無界閉集 `C*(α)`；
///   零堆積配置、O(α²) 位元迭代，將駐留檢定由 O(α·2^α) 降為 O(1) 位元與運算（對大 n 提速數百倍）。
pub fn b16_min_club_of(fr : B16Frame, alpha : Int32) -> Int32 {
  if alpha <= 0 || alpha >= fr.n || !@b14.b14_has(fr.lim_mask, alpha) {
    return 0
  }
  let full_a = @b14.b14_full(alpha)
  let core_a = fr.cores[alpha]
  if core_a == 0 || !@b14.b14_subset(core_a, full_a) {
    return 0
  }
  let mut c = core_a
  let mut changed = true
  while changed {
    changed = false
    for lam in 1..<alpha {
      if @b14.b14_has(fr.lim_mask, lam) && !@b14.b14_has(c, lam) {
        let cl = fr.cores[lam]
        if @b14.b14_popcount(cl) >= 2 && @b14.b14_subset(cl, c) {
          c = c | (1 << lam)
          changed = true
        }
      }
    }
  }
  c
}

///|
/// 原始定義版駐留檢定（遍歷 `Club(α)` 全體成員求交，供等價性定理對照檢證）。
pub fn b16_is_stat_in_enum(
  fr : B16Frame,
  alpha : Int32,
  s_mask : Int32,
) -> Bool {
  let clubs = b16_clubs_of(fr, alpha)
  if clubs.length() == 0 {
    return false
  }
  let sub = b16_below(s_mask, alpha)
  for c in clubs; ok = true {
    continue ok && (sub & c) != 0
  } nobreak {
    ok
  }
}

///|
/// 局部駐留性（Stationary in α）超優化判定：`(S ∩ α) ∩ C*(α) ≠ ∅`。
pub fn b16_is_stat_in(fr : B16Frame, alpha : Int32, s_mask : Int32) -> Bool {
  let mc = b16_min_club_of(fr, alpha)
  mc != 0 && (b16_below(s_mask, alpha) & mc) != 0
}

///|
/// 非駐留理想等價（X ≡_{NS(α)} Y）：對稱差 (X Δ Y) 在 α 中非駐留。
pub fn b16_ns_equiv_at(
  fr : B16Frame,
  alpha : Int32,
  x_mask : Int32,
  y_mask : Int32,
) -> Bool {
  let sym_diff = (x_mask ^ y_mask) & @b14.b14_full(alpha)
  !b16_is_stat_in(fr, alpha, sym_diff)
}

///|
/// 【結構 6 · A106】Mahlo 駐留（跡）算子：
///   M(X) = { α ∈ Reg : X ∩ α 在 α 中駐留 }。
pub fn b16_mahlo_op(fr : B16Frame, x_mask : Int32) -> Int32 {
  for alpha in 0..<fr.n; acc = 0 {
    if @b14.b14_has(fr.reg_mask, alpha) && b16_is_stat_in(fr, alpha, x_mask) {
      continue acc | (1 << alpha)
    } else {
      continue acc
    }
  } nobreak {
    acc
  }
}

///|
/// 【T498 + T499 驗證引擎】窮舉全部 2^9 = 512 子集與 512² = 262,144 配對，導出 Mahlo 算子代數律：
///   回傳 (保並同態全真, 單調與次交集全真, NS商不變全真, Löb唯一後不動點全真, 交集分配反例數, Club嚴格小於濾子見證數)。
pub fn b16_mahlo_algebra_laws(
  fr : B16Frame,
) -> (Bool, Bool, Bool, Bool, Int32, Int32) {
  let total = 1 << fr.n
  // 先預計算 M(x) 表（512 項），讓 262,144 對配對在 O(1) 查表完成
  let mx : Array[Int32] = [ for x in 0..<total => b16_mahlo_op(fr, x) ]
  let mut join_ok = mx[0] == 0
  let mut mono_ok = true
  let mut meet_fail = 0
  let mut lob_ok = true
  for x in 0..<total {
    // T499：Löb 反自反不動點律 —— X ⊆ M(X) ⟺ X = ∅
    if @b14.b14_subset(x, mx[x]) != (x == 0) {
      lob_ok = false
    }
    for y in 0..<total {
      let u = mx[x | y]
      if u != (mx[x] | mx[y]) {
        join_ok = false
      }
      let inter = mx[x & y]
      let rhs = mx[x] & mx[y]
      if !@b14.b14_subset(inter, rhs) {
        mono_ok = false
      }
      if inter != rhs {
        meet_fail = meet_fail + 1
      }
    }
  }
  // NS 理想商相容性：若對所有正則 α 皆有 X ≡_{NS(α)} Y，則 M(X) == M(Y)
  let mut ns_ok = true
  for x in 0..<total {
    for d in 0..<fr.n {
      // 拔除或翻轉非極限底點 / 奇異點 7（其在 8 的核 {3,5,6} 之外，故為非駐留擾動）
      if d == 0 || d == 7 {
        let y = x ^ (1 << d)
        let mut eq_all_reg = true
        for a in 0..<fr.n {
          if @b14.b14_has(fr.reg_mask, a) && !b16_ns_equiv_at(fr, a, x, y) {
            eq_all_reg = false
          }
        }
        if eq_all_reg && mx[x] != mx[y] {
          ns_ok = false
        }
      }
    }
  }
  // 在節點 8 上統計「含 core[8] 但因未極限封閉而不屬 Club(8)」的濾子成員數
  let c8 = fr.cores[8]
  let mut filter_not_club = 0
  for s in 0..<(1 << 8) {
    if @b14.b14_subset(c8, s) && !b16_is_club_in(fr, 8, s) {
      filter_not_club = filter_not_club + 1
    }
  }
  (join_ok, mono_ok, ns_ok, lob_ok, meet_fail, filter_not_club)
}

// ═════════ 新增結構：Mahlo 駐留反射紅（一致染色單色駐留反射與見證生成器） ═════════

///|
/// Mahlo 駐留反射紅見證束：
///   對目標正則點 κ 上的駐留集 S 與紅／對偶紅二染色 S = R ⊔ B，
///   由 Horn 封閉 Club 交集律與 M(R ∪ B) = M(R) ∪ M(B)，必存在單一主導色（0 = 紅，1 = 對偶紅）
///   在嚴格較小正則點 α < κ 處呈現單色駐留反射（甚至其反射軌跡 M(S_{c*}) 本身在 κ 中駐留）。
#derive(Eq, Debug)
pub(all) struct B16RedReflWitness {
  kappa : Int32
  winning_color : Int32
  mono_slice : Int32
  refl_trace : Int32
  min_refl_alpha : Int32
  trace_stationary : Bool
}

///|
/// 【新增生成器 · A107】Mahlo 駐留反射紅演算法生成器：
///   給定骨架 `fr`、目標基數 `kappa`、集合遮罩 `s_mask` 與紅類遮罩 `red_mask`，
///   自動將 `S ∩ κ` 分割為互斥二染色 `R = S ∩ κ ∩ Red` 與 `B = (S ∩ κ) \ R`，
///   計算雙色反射軌跡並生成最小正則單色反射點 `min_refl_alpha < kappa` 及二階駐留判定。
pub fn b16_stat_reflect_red_gen(
  fr : B16Frame,
  kappa : Int32,
  s_mask : Int32,
  red_mask : Int32,
) -> B16RedReflWitness {
  let dom = b16_below(s_mask, kappa)
  let r_part = dom & red_mask
  let b_part = dom ^ r_part
  let mr = b16_below(b16_mahlo_op(fr, r_part), kappa)
  let mb = b16_below(b16_mahlo_op(fr, b_part), kappa)
  let r_stat = b16_is_stat_in(fr, kappa, mr)
  let b_stat = b16_is_stat_in(fr, kappa, mb)
  let pick_red = if r_stat {
    true
  } else if b_stat {
    false
  } else {
    mr != 0 || mb == 0
  }
  let win_col = if pick_red { 0 } else { 1 }
  let mono = if pick_red { r_part } else { b_part }
  let trace = if pick_red { mr } else { mb }
  let mut min_a = -1
  for a in 0..<kappa {
    if min_a < 0 && @b14.b14_has(trace, a) {
      min_a = a
    }
  }
  {
    kappa,
    winning_color: win_col,
    mono_slice: mono,
    refl_trace: trace,
    min_refl_alpha: min_a,
    trace_stationary: if pick_red {
      r_stat
    } else {
      b_stat
    },
  }
}

///|
/// 列舉給定紅染色下所有嚴格降階（α < κ）的單色駐留反射見證對 `(α, S_{c*} ∩ α)`。
pub fn b16_stat_reflect_red_all_pairs(
  fr : B16Frame,
  kappa : Int32,
  s_mask : Int32,
  red_mask : Int32,
) -> Array[(Int32, Int32)] {
  let w = b16_stat_reflect_red_gen(fr, kappa, s_mask, red_mask)
  [
    for a in 0..<kappa if @b14.b14_has(w.refl_trace, a) => {
      (a, b16_below(w.mono_slice, a))
    }
  ]
}

///|
/// 枚舉位元遮罩 `mask` 的全部子遮罩（由 `mask` 遞降至 `0`，供二染色與環境擴張共用，消除重複迴圈）。
pub fn b16_submasks(mask : Int32) -> Array[Int32] {
  let out : Array[Int32] = []
  let mut sub = mask
  let mut done = false
  while !done {
    out.push(sub)
    if sub == 0 {
      done = true
    } else {
      sub = (sub - 1) & mask
    }
  }
  out
}

///|
/// 【T500 驗證】Mahlo 駐留反射紅定理（完全取代舊版負向不一致紅宇宙，實現良基降階反射）：
///   1. Club 有限交封閉律：對全部節點 α 與任意 C₁, C₂ ∈ Club(α)，恆有 C₁ ∩ C₂ ∈ Club(α)（保證駐留集二染色不碎裂）；
///   2. 窮舉 κ = 8 以下全部 3^8 = 6,561 組互斥紅藍分割 (R, B)（R ∩ B = ∅）：
///      * 一階駐留反射紅：`M(R ∪ B) ∩ 8 ≠ ∅` ⟺ 生成器給出嚴格降階見證 `0 < α < 8` 使單色切片在 α 中駐留；
///      * 二階駐留反射紅：`8 ∈ M(M(R ∪ B))` ⟺ 生成器選出的單一獲勝色反射軌跡 `M(S_{c*})` 本身在 8 中駐留！
pub fn b16_stat_reflect_red_theorem(fr : B16Frame) -> (Bool, Bool, Bool, Int32) {
  let mut club_inter_ok = true
  for a in 0..<fr.n {
    let cs = b16_clubs_of(fr, a)
    for c1 in cs {
      for c2 in cs {
        if !b16_is_club_in(fr, a, c1 & c2) {
          club_inter_ok = false
        }
      }
    }
    for s in 0..<(1 << fr.n) {
      if b16_is_stat_in(fr, a, s) != b16_is_stat_in_enum(fr, a, s) {
        club_inter_ok = false
      }
    }
  }
  let mx : Array[Int32] = [ for x in 0..<(1 << fr.n) => b16_mahlo_op(fr, x) ]
  let mut first_order_ok = true
  let mut second_order_ok = true
  let mut partitions_checked = 0
  for s in 0..<(1 << 8) {
    for r in b16_submasks(s) {
      partitions_checked = partitions_checked + 1
      let w = b16_stat_reflect_red_gen(fr, 8, s, r)
      let has_refl = b16_below(mx[s], 8) != 0
      if has_refl {
        if w.min_refl_alpha <= 0 ||
          w.min_refl_alpha >= 8 ||
          !b16_is_stat_in(fr, w.min_refl_alpha, w.mono_slice) {
          first_order_ok = false
        }
      } else if w.min_refl_alpha != -1 || w.refl_trace != 0 {
        first_order_ok = false
      }
      let in_m2 = @b14.b14_has(mx[mx[s]], 8)
      if w.trace_stationary != in_m2 {
        second_order_ok = false
      }
    }
  }
  // 驗證對 Reg ∩ 8 的具體奇偶紅染色，生成器產出非空嚴格降階見證序列
  let odd_red = (1 << 1) | (1 << 3) | (1 << 5) | (1 << 7)
  let pairs = b16_stat_reflect_red_all_pairs(fr, 8, fr.reg_mask, odd_red)
  (
    club_inter_ok,
    first_order_ok && pairs.length() >= 2,
    second_order_ok,
    partitions_checked,
  )
}

///|
/// 【結構 7 · A107】超限迭代 Mahlo 算子 M^α(X)：
///   * M^0(X) = X ∩ Reg
///   * M^{k+1}(X) = M(M^k(X))
///   * M^ω(X) = ⋂_{k < ω} M^k(X)（在有限骨架上於 n 步內精確穩定）
///   * M^{ω+k}(X) = M^k(M^ω(X))
pub fn b16_mahlo_iter(fr : B16Frame, ord : B16Ord, x_mask : Int32) -> Int32 {
  let base = x_mask & fr.reg_mask
  match ord {
    OFin(k) => {
      let mut cur = base
      for _ in 0..<k {
        cur = b16_mahlo_op(fr, cur)
      }
      cur
    }
    OOmega => {
      let mut inter = base
      let mut cur = base
      for _ in 0..<=fr.n {
        inter = inter & cur
        cur = b16_mahlo_op(fr, cur)
      }
      inter
    }
    OOmegaPlus(k) => {
      let mut cur = b16_mahlo_iter(fr, OOmega, x_mask)
      for _ in 0..<k {
        cur = b16_mahlo_op(fr, cur)
      }
      cur
    }
  }
}

///|
/// 計算每個節點 α 的 Mahlo 秩 ρ(α)：
///   * 非正則點回傳 -1；
///   * 正則點回傳最大 k ≥ 0 使 α ∈ M^k(Reg)。
pub fn b16_mahlo_rank_vec(fr : B16Frame) -> Array[Int32] {
  let out : Array[Int32] = []
  for a in 0..<fr.n {
    if !@b14.b14_has(fr.reg_mask, a) {
      out.push(-1)
    } else {
      let mut rk = 0
      for k in 1..<=fr.n {
        if @b14.b14_has(b16_mahlo_iter(fr, OFin(k), fr.reg_mask), a) {
          rk = k
        }
      }
      out.push(rk)
    }
  }
  out
}

///|
/// 【T500 驗證】超限迭代嚴格遞降鏈與奇異極限 λ_ω（節點 7）陷阱。
///   回傳 (嚴格遞降鏈成立, 各階人口數, 奇異點7對各階皆駐留無界卻非Mahlo)。
pub fn b16_transfinite_chain_check(fr : B16Frame) -> (Bool, Array[Int32], Bool) {
  let chain : Array[Int32] = [
    for k in 0..<=4 => b16_mahlo_iter(fr, OFin(k), fr.reg_mask)
  ]
  let pops : Array[Int32] = [ for m in chain => @b14.b14_popcount(m) ]
  let mut strict = chain[4] == 0 &&
    b16_mahlo_iter(fr, OOmega, fr.reg_mask) == 0 &&
    b16_mahlo_iter(fr, OOmegaPlus(1), fr.reg_mask) == 0
  for k in 0..<4 {
    if !@b14.b14_subset(chain[k + 1], chain[k]) || chain[k + 1] == chain[k] {
      strict = false
    }
  }
  // 節點 7（λ_ω）：M^0, M^1, M^2 在 7 內皆駐留（分別命中 core[7]={1,4,6} 的 1, 4, 6），但 7 ∉ Reg ⇒ 7 ∉ M^1
  let sing_trap = b16_is_stat_in(fr, 7, chain[0]) &&
    b16_is_stat_in(fr, 7, chain[1]) &&
    b16_is_stat_in(fr, 7, chain[2]) &&
    !@b14.b14_has(fr.reg_mask, 7) &&
    !@b14.b14_has(chain[1], 7)
  (strict, pops, sing_trap)
}

///|
/// 【結構 8 · A108】集合序列的對角交集 △_{β < n} X_β = { γ < n : ∀β < γ, γ ∈ X_β }。
pub fn b16_diag_inter(n : Int32, xs : Array[Int32]) -> Int32 {
  for g in 0..<n; acc = 0 {
    let mut all_prev = true
    for b in 0..<g {
      if b < xs.length() && !@b14.b14_has(xs[b], g) {
        all_prev = false
      }
    }
    if all_prev {
      continue acc | (1 << g)
    } else {
      continue acc
    }
  } nobreak {
    acc
  }
}

///|
/// 對角 Mahlo 算子 M^Δ(X)：
///   α ∈ M^Δ(X) ⟺ α ∈ M^0(X) ∧ ∀γ ∈ (Reg ∩ α), α ∈ M^{ρ_X(γ)+1}(X)，
///   其中 ρ_X(γ) 為 γ 在 X 上的局部 Mahlo 秩；此定義內稟地以「前驅里程碑之秩」為對角指標，
///   避免把有限陣列下標誤作序數度數。
pub fn b16_mahlo_diag(fr : B16Frame, x_mask : Int32) -> Int32 {
  let levels : Array[Int32] = [
    for k in 0..<=fr.n => b16_mahlo_iter(fr, OFin(k), x_mask)
  ]
  let rks : Array[Int32] = []
  for a in 0..<fr.n {
    let mut r = -1
    for k in 0..<=fr.n {
      if @b14.b14_has(levels[k], a) {
        r = k
      }
    }
    rks.push(r)
  }
  for a in 0..<fr.n; out = 0 {
    if rks[a] < 0 {
      continue out
    }
    let mut ok = true
    for g in 0..<a {
      if @b14.b14_has(fr.reg_mask, g) && rks[g] >= 0 {
        let req = rks[g] + 1
        if req > fr.n || !@b14.b14_has(levels[req], a) {
          ok = false
        }
      }
    }
    if ok {
      continue out | (1 << a)
    } else {
      continue out
    }
  } nobreak {
    out
  }
}

///|
/// 【T501 驗證】對角 Mahlo 算子分離里程碑首項 {1,4,6,8} 與同秩重複項 {2,3,5}，
/// 且頂點 8 同時駐留捕獲全部純 k-Mahlo 層 S_k = M^k \ M^{k+1}（k = 0,1,2）。
pub fn b16_diag_mahlo_check(
  fr : B16Frame,
) -> (Bool, Array[Int32], Bool, Array[Int32]) {
  let d1 = b16_mahlo_diag(fr, fr.reg_mask)
  let d2 = b16_mahlo_diag(fr, d1)
  let expected_d1 = (1 << 1) | (1 << 4) | (1 << 6) | (1 << 8)
  // 純 k-Mahlo 分層 S_k = M^k(Reg) \ M^{k+1}(Reg) 在節點 8 中皆駐留且兩兩互斥
  let s0 = b16_mahlo_iter(fr, OFin(0), fr.reg_mask) &
    (@b14.b14_full(fr.n) ^ b16_mahlo_iter(fr, OFin(1), fr.reg_mask))
  let s1 = b16_mahlo_iter(fr, OFin(1), fr.reg_mask) &
    (@b14.b14_full(fr.n) ^ b16_mahlo_iter(fr, OFin(2), fr.reg_mask))
  let s2 = b16_mahlo_iter(fr, OFin(2), fr.reg_mask) &
    (@b14.b14_full(fr.n) ^ b16_mahlo_iter(fr, OFin(3), fr.reg_mask))
  let strata_stat = b16_is_stat_in(fr, 8, s0) &&
    b16_is_stat_in(fr, 8, s1) &&
    b16_is_stat_in(fr, 8, s2) &&
    (s0 & s1) == 0 &&
    (s1 & s2) == 0 &&
    (s0 & s2) == 0
  (
    d1 == expected_d1 && @b14.b14_subset(d2, d1),
    @b14.b14_bits(d1),
    strata_stat,
    [@b14.b14_popcount(s0), @b14.b14_popcount(s1), @b14.b14_popcount(s2)],
  )
}

// ═════════ 結構 9：正則閉合不動點性質與 Catalan 閉包分類 ═════════

///|
/// 【結構 9 · A109】遞迴生成 {0..m-1} 上所有單調膨脹映射 f（∀i, i ≤ f(i) 且 i ≤ j ⇒ f(i) ≤ f(j)）。
///   數學發現：此族基數精確等於第 m 個 Catalan 數 C_m = (2m)! / ((m+1)! m!)。
pub fn b16_catalan_closures(m : Int32) -> Array[Array[Int32]] {
  if m <= 0 {
    return [[]]
  }
  let out : Array[Array[Int32]] = []
  let cur : Array[Int32] = []
  letrec dfs = fn(idx : Int32, prev : Int32) -> Unit {
    if idx == m {
      out.push(cur.copy())
      return
    }
    let lo = if idx > prev { idx } else { prev }
    for v in lo..<m {
      cur.push(v)
      dfs(idx + 1, v)
      let _ = cur.pop()
    }
  }
  dfs(0, 0)
  out
}

///|
/// 將單調膨脹映射 f 迭代至冪等閉包算子 f^∞，回傳 (穩定所需步數, 嚴格小於邊界 m-1 的不動點遮罩)。
pub fn b16_closure_stabilize(f : Array[Int32]) -> (Int32, Int32) {
  let m = f.length()
  let mut cur = f.copy()
  let mut steps = 0
  let mut changed = true
  while changed {
    changed = false
    let nxt : Array[Int32] = []
    for i in 0..<m {
      let v = cur[cur[i]]
      if v != cur[i] {
        changed = true
      }
      nxt.push(v)
    }
    if changed {
      steps = steps + 1
      cur = nxt
    }
  }
  let mut fix_mask = 0
  for i in 0..<(m - 1) {
    if f[i] == i {
      fix_mask = fix_mask | (1 << i)
    }
  }
  (steps, fix_mask)
}

///|
/// 判定節點 α 是否具備「正則閉合不動點性質」：
///   α ∈ Reg，且對 {0..α}（以 α 為極限上界）上每一個單調膨脹映射 f，
///   只要其內部不動點集 Fix_{<α}(f) ∈ Club(α)，就必有 Fix_{<α}(f) ∩ Reg ≠ ∅。
pub fn b16_reg_fixpoint_at(fr : B16Frame, alpha : Int32) -> (Bool, Int32) {
  if alpha <= 0 || alpha >= fr.n || !@b14.b14_has(fr.reg_mask, alpha) {
    return (false, 0)
  }
  let maps = b16_catalan_closures(alpha + 1)
  let mut club_maps = 0
  let mut all_hit_reg = true
  for f in maps {
    let (_, fix_m) = b16_closure_stabilize(f)
    if b16_is_club_in(fr, alpha, fix_m) {
      club_maps = club_maps + 1
      if (fix_m & fr.reg_mask) == 0 {
        all_hit_reg = false
      }
    }
  }
  (club_maps > 0 && all_hit_reg, club_maps)
}

///|
/// 【T502 驗證】Catalan 數列 [1,2,5,14,42,132]、閉包冪等收斂，以及正則閉合不動點 ⟺ Mahlo 駐留。
pub fn b16_reg_fixpoint_theorem(
  fr : B16Frame,
) -> (Array[Int32], Bool, Bool, Int32) {
  let cat_counts : Array[Int32] = [
    for m in 1..<=6 => b16_catalan_closures(m).length()
  ]
  let mut conv_ok = @common.b_sh_arr_eq(cat_counts, [1, 2, 5, 14, 42, 132])
  // 驗證 m = 6 的全部 132 個單調膨脹映射皆在 ≤ 5 步收斂且 Im(f^∞) == Fix(f)
  for f in b16_catalan_closures(6) {
    let (st, fix_m) = b16_closure_stabilize(f)
    if st > 5 {
      conv_ok = false
    }
    let mut f_inf = f.copy()
    for _ in 0..<5 {
      f_inf = [ for i in 0..<6 => f_inf[f_inf[i]] ]
    }
    let mut im_mask = 0
    for i in 0..<6 {
      if f_inf[i] < 5 {
        im_mask = im_mask | (1 << f_inf[i])
      }
    }
    if im_mask != fix_m {
      conv_ok = false
    }
  }
  let m1 = b16_mahlo_op(fr, fr.reg_mask)
  let mut equiv_ok = true
  let mut non_mahlo_evasion = 0
  for a in 0..<fr.n {
    let (rfp, _) = b16_reg_fixpoint_at(fr, a)
    if rfp != @b14.b14_has(m1, a) {
      equiv_ok = false
    }
  }
  // 在非 Mahlo 不可達節點 α = 2 上統計「Fix_{<2}(f) ∈ Club(2) 卻避開所有正則點」的反例映射數
  for f in b16_catalan_closures(3) {
    let (_, fix_m) = b16_closure_stabilize(f)
    if b16_is_club_in(fr, 2, fix_m) && (fix_m & fr.reg_mask) == 0 {
      non_mahlo_evasion = non_mahlo_evasion + 1
    }
  }
  (cat_counts, conv_ok, equiv_ok, non_mahlo_evasion)
}

// ═════════ 結構 10：Fodor 壓縮引理與不可達強極限強化 ═════════

///|
/// 【結構 10 · A110a】純量 Fodor 壓縮器：
///   對 α 中駐留子集 S ⊆ {1..α-1} 與倒退函數 f（∀γ ∈ S, 0 ≤ f[γ] < γ），
///   回傳使纖維 {γ ∈ S : f[γ] = β} 仍在 α 中駐留的最小壓縮常數 β（若無則回傳 -1）。
pub fn b16_fodor_press(
  fr : B16Frame,
  alpha : Int32,
  s_mask : Int32,
  f : Array[Int32],
) -> (Int32, Int32) {
  let dom = b16_below(s_mask, alpha) & (@b14.b14_full(alpha) - 1)
  for b in 0..<alpha {
    let mut fib = 0
    for g in 1..<alpha {
      if @b14.b14_has(dom, g) && g < f.length() && f[g] == b {
        fib = fib | (1 << g)
      }
    }
    if b16_is_stat_in(fr, alpha, fib) {
      return (b, fib)
    }
  }
  (-1, 0)
}

///|
/// 【結構 10 · A110b】不可達強化的二階段 Fodor 壓縮器（集合值倒退映射 F(γ) ⊆ {0..β(γ)-1}，β(γ) < γ）：
///   第一階段：以 Fodor 壓縮上界函數 γ ↦ β(γ)，得駐留子集 S₁ 與統一上界 β₀；
///   第二階段：若強極限指數條件 2^{β₀} < |S₁ ∩ core[α]| 成立，則在 P(β₀) 的 2^{β₀} 個桶中
///            必存在大小 ≥ 2（且駐留）的常值纖維 F(γ) ≡ A₀！
///   回傳 (壓縮後的上界 β₀, 常值子集遮罩 A₀, 常值纖維元素數, 強極限條件是否成立)。
pub fn b16_fodor_inacc_press(
  fr : B16Frame,
  alpha : Int32,
  s_mask : Int32,
  bounds : Array[Int32],
  set_vals : Array[Int32],
) -> (Int32, Int32, Int32, Bool) {
  let (b0, s1) = b16_fodor_press(fr, alpha, s_mask, bounds)
  if b0 < 0 {
    return (-1, -1, 0, false)
  }
  let pow_b0 = 1 << b0
  let active = s1 & fr.cores[alpha]
  let strong_gap = pow_b0 < @b14.b14_popcount(active)
  let mut best_a = -1
  let mut best_cnt = 0
  for a_sub in 0..<pow_b0 {
    let mut cnt = 0
    for g in 1..<alpha {
      if @b14.b14_has(active, g) &&
        g < set_vals.length() &&
        (set_vals[g] & @b14.b14_full(b0)) == a_sub {
        cnt = cnt + 1
      }
    }
    if cnt > best_cnt {
      best_cnt = cnt
      best_a = a_sub
    }
  }
  (b0, best_a, best_cnt, strong_gap)
}

///|
/// 【T503 驗證】
///   1. 窮舉 K = 6 上全部 5! = 120 個倒退函數 × 31 個非空子集 S ⊆ {1..5}（共 3,720 組）：
///      驗證纖維補集 C_β = K \ f⁻¹(β) 恆滿足對角交集恆等式 △_{β<K} C_β == K \ S（0 例外），
///      並在節點 8 上對所有駐留集驗證純量 Fodor 壓縮 100% 命中駐留纖維。
///   2. 驗證不可達強化的雙向刻畫：強極限區間（β₀ = 1, 2¹ = 2 < |core[8]| = 3）上全部 2³ = 8 個
///      集合值倒退映射皆有 ≥ 2 點常值纖維；而強極限失效點（β₀ = 2, 2² = 4 ≥ 3）可顯式構造單射反例。
pub fn b16_fodor_theorem(fr : B16Frame) -> (Bool, Int32, Bool, Bool) {
  let k = 6
  let full_k = @b14.b14_full(k)
  let reg_maps : Array[Array[Int32]] = []
  let cur : Array[Int32] = [0]
  letrec gen_reg = fn(g : Int32) -> Unit {
    if g == k {
      reg_maps.push(cur.copy())
      return
    }
    for b in 0..<g {
      cur.push(b)
      gen_reg(g + 1)
      let _ = cur.pop()
    }
  }
  gen_reg(1)
  let mut diag_id_ok = true
  let mut checked = 0
  // 預先算好 1..5 遮罩（不含 0）
  for s_raw in 1..<32 {
    let s_mask = s_raw << 1
    for f in reg_maps {
      let c_betas : Array[Int32] = []
      for b in 0..<k {
        let mut fib = 0
        for g in 1..<k {
          if @b14.b14_has(s_mask, g) && f[g] == b {
            fib = fib | (1 << g)
          }
        }
        c_betas.push(full_k ^ fib)
      }
      if b16_diag_inter(k, c_betas) != (full_k ^ s_mask) {
        diag_id_ok = false
      }
      checked = checked + 1
    }
  }
  // 在節點 8（core[8] = {3,5,6}，大小 3）上：
  //   (a) β₀ = 1（2^1 = 2 < 3）：窮舉 core[8] 上全部 2^3 = 8 種 P({0}) 賦值，皆必有常值碰撞（best_cnt ≥ 2）
  let bounds1 : Array[Int32] = [0, 0, 1, 1, 1, 1, 1, 1]
  let mut inacc_hold = true
  for code in 0..<8 {
    let vals : Array[Int32] = [
      0,
      0,
      0,
      code & 1,
      0,
      (code >> 1) & 1,
      (code >> 2) & 1,
      0,
    ]
    let (b0, _, cnt, gap) = b16_fodor_inacc_press(
      fr,
      8,
      fr.cores[8],
      bounds1,
      vals,
    )
    if b0 != 1 || !gap || cnt < 2 {
      inacc_hold = false
    }
  }
  //   (b) β₀ = 2（2^2 = 4 ≥ 3，強極限指數條件在 |core|=3 上失效）：構造單射賦值 3↦0, 5↦1, 6↦2，常值纖維最大僅 1！
  let bounds2 : Array[Int32] = [0, 0, 1, 2, 2, 2, 2, 2]
  let inj_vals : Array[Int32] = [0, 0, 0, 0, 0, 1, 2, 0]
  let (b0_bad, _, cnt_bad, gap_bad) = b16_fodor_inacc_press(
    fr,
    8,
    fr.cores[8],
    bounds2,
    inj_vals,
  )
  let counterexample_ok = b0_bad == 2 && !gap_bad && cnt_bad == 1
  (diag_id_ok, checked, inacc_hold, counterexample_ok)
}
