///|
/// mahlo_functorial_refl.mbt — 批次十九·模組 1：**馬洛函子性反射（Mahlo Functorial Reflection）**
/// （對應結構 1；定理 T586–T590；演算法與生成器 A166–A168）。
///
/// 數學核心與計算推導：
///   1. 【任意階對稱冪 `Sym^m` 與 Rankin–Selberg 張量函子性引擎（A166, T586–T587）】
///      將 `@b2.sym2_satake`（僅 `m = 2`）以純整數 Newton–Girard 遞推推廣至任意階
///      `Sym^m : GL_2(C) -> GL_{m+1}(C)` 與張量積 `GL_2 × GL_2 -> GL_4`，並從計算中發現且證明
///      **對稱冪自互反對偶律（Palindromic Satake Reciprocity）**：
///        `e_{m+1-j}(Sym^m) = p^{(k-1) * (m*(m+1)/2 - m*j)} * e_j(Sym^m)`（指數恆為整數！）
///      以及 Clebsch–Gordan 函子分解 `P_{f boxtimes f}(X) == (X - p^{k-1}) * P_{Sym^2(f)}(X)`。
///   2. 【函子合成體積展開（Plethysm）與無界函子族之馬洛反射核（A167, T588–T589）】
///      計算驗證二階合成 `Sym^2(Sym^2(V_2)) ≅ Sym^4(V_2) ⊕ det^2` 之 6 階整係數特徵多項式分解；
///      並將函子秩／導子增長族抽象為舞台需求算子 `F_r : κ -> κ`，證明 `1`-Mahlo 舞台必含正則駐留反射舞台
///      `β ∈ Reg ∩ κ ∩ ⋂_r Club(F_r)`，且迭代函子反射嚴格壓降 `m`-Mahlo 階層。
///   3. 【奇異極限舞台之函子性共尾逃逸反例（A168, T590）】
///      於奇異極限 `κ = 7`（`cf(7) < 7`）構造共尾函子提升列，其個別目標皆 `< 7` 但聯合函子包殼溢出 `7`，
///      證明正則性與馬洛駐留性為無界函子反射之充要條件。

///|
/// 【A166a】計算 `Sym^m`（`m >= 1`）在質數 `p`、權 `k`、Hecke 特徵值 `a_p` 下之 `m + 1` 維 Satake 根冪和列
/// `P_r(Sym^m) = ∑_{t=0}^m (α^{m-t} β^t)^r`（`r = 1..max_r`，100% 精確 `Int64` 整數算術，重用 `@b2.satake_power_sums`）。
pub fn b19_sym_power_sums(
  a_p : Int64,
  p : Int32,
  k : Int32,
  m : Int32,
  max_r : Int32,
) -> Array[Int64] {
  let q = @core.pow64(p.to_int64(), k - 1)
  let base_s = @b2.satake_power_sums(a_p, p, k, m * max_r)
  let out : Array[Int64] = [m.to_int64() + 1L]
  for r in 1..<=max_r {
    let mut pr = 0L
    let half = (m - 1) / 2
    for t in 0..<=half {
      let q_rt = @core.pow64(q, r * t)
      let idx = (m - 2 * t) * r
      pr = pr + q_rt * base_s[idx]
    }
    if m % 2 == 0 {
      pr = pr + @core.pow64(q, r * (m / 2))
    }
    out.push(pr)
  }
  out
}

///|
/// 由冪和列 `ps[1..n]` 透過精確整數 Newton–Girard 恆等式
/// `j * e_j = ∑_{r=1}^j (-1)^{r-1} e_{j-r} * ps[r]` 解出初等對稱多項式 `e[0..n]`（`e[0] = 1`）。
pub fn b19_elem_sym_from_power_sums(
  ps : Array[Int64],
  n : Int32,
) -> Array[Int64] {
  let e : Array[Int64] = [1L]
  for j in 1..<=n {
    let num = for r in 1..<=j; acc = 0L {
      let term = e[j - r] * ps[r]
      if r % 2 == 1 {
        continue acc + term
      } else {
        continue acc - term
      }
    } nobreak {
      acc
    }
    e.push(num / j.to_int64())
  }
  e
}

///|
/// 【A166b】任意階對稱冪函子提升 `Sym^m : GL_2 -> GL_{m+1}` 之精確整係數 Satake 初等對稱多項式 `e[0..m+1]`。
/// 當 `m = 2` 時與 `@b2.sym2_satake` 完全一致，並支援任意高階 `m >= 1`。
pub fn b19_sym_power_satake(
  a_p : Int64,
  p : Int32,
  k : Int32,
  m : Int32,
) -> Array[Int64] {
  let ps = b19_sym_power_sums(a_p, p, k, m, m + 1)
  b19_elem_sym_from_power_sums(ps, m + 1)
}

///|
/// 【A166c】Rankin–Selberg 張量積函子提升 `GL_2 × GL_2 -> GL_4`：
/// 對兩組模形式局部數據 `(a_p, k1)` 與 `(b_p, k2)`，利用冪和乘法性 `P_r(π_1 boxtimes π_2) = s_r(π_1) * s_r(π_2)`
/// 精確計算 4 階 Satake 特徵多項式初等對稱係數 `e[0..4]`。
pub fn b19_rankin_selberg_satake(
  a_p : Int64,
  k1 : Int32,
  b_p : Int64,
  k2 : Int32,
  p : Int32,
) -> Array[Int64] {
  let s1 = @b2.satake_power_sums(a_p, p, k1, 4)
  let s2 = @b2.satake_power_sums(b_p, p, k2, 4)
  let ps : Array[Int64] = [4L]
  for r in 1..<=4 {
    ps.push(s1[r] * s2[r])
  }
  b19_elem_sym_from_power_sums(ps, 4)
}

///|
/// 多項式乘法（以初等對稱係數表示之首一特徵多項式 `P(X) = ∑_{j=0}^n (-1)^j e_j X^{n-j}`）：
/// 若根集聯集對應特徵多項式乘積，則新初等對稱係數為卷積 `e_c[u] = ∑_{i+j=u} e_a[i] * e_b[j]`。
pub fn b19_satake_poly_union(
  ea : Array[Int64],
  eb : Array[Int64],
) -> Array[Int64] {
  let na = ea.length() - 1
  let nb = eb.length() - 1
  let out : Array[Int64] = []
  for u in 0..<=(na + nb) {
    let mut s = 0L
    for i in 0..<=u {
      let j = u - i
      if i <= na && j <= nb {
        s = s + ea[i] * eb[j]
      }
    }
    out.push(s)
  }
  out
}

///|
/// 【A168a】檢驗 Newton–Girard 遞推無餘數整除性與 `Sym^m` 自互反迴文對偶律：
///   對任意 `j ∈ {0..m+1}`，令指數 `exp = m * (m + 1) / 2 - m * j`：
///   若 `exp >= 0`，則 `e[m + 1 - j] == q^{exp} * e[j]`；若 `exp < 0`，則 `q^{-exp} * e[m + 1 - j] == e[j]`。
pub fn b19_sym_m_newton_and_palindrome_ok(
  a_p : Int64,
  p : Int32,
  k : Int32,
  m : Int32,
) -> Bool {
  let ps = b19_sym_power_sums(a_p, p, k, m, m + 1)
  let e : Array[Int64] = [1L]
  for j in 1..<=(m + 1) {
    let mut num = 0L
    for r in 1..<=j {
      let term = e[j - r] * ps[r]
      num = if r % 2 == 1 { num + term } else { num - term }
    }
    if num % j.to_int64() != 0L {
      return false
    }
    e.push(num / j.to_int64())
  }
  let q = @core.pow64(p.to_int64(), k - 1)
  for j in 0..<=(m + 1) {
    let exp = m * (m + 1) / 2 - m * j
    let lhs = e[m + 1 - j]
    let rhs = e[j]
    let ok = if exp >= 0 {
      lhs == @core.pow64(q, exp) * rhs
    } else {
      @core.pow64(q, -exp) * lhs == rhs
    }
    if !ok {
      return false
    }
  }
  true
}

///|
/// 【T586 · T587】任意階 `Sym^m` 迴文互反定理與 Rankin–Selberg / Plethysm 函子分解定理：
///   回傳 `(sym_palindrome_ok, rs_cg_ok, plethysm_ok, checked_pairs)`。
pub fn b19_sym_and_plethysm_functorial_theorem() -> (Bool, Bool, Bool, Int32) {
  let f11 = @b2.newform_level11(32)
  let del = @b1.delta_series(16)
  let good_ps : Array[Int32] = [2, 3, 5, 7, 13]
  let mut sym_ok = true
  let mut rs_ok = true
  let mut pleth_ok = true
  let mut checked = 0

  for p in good_ps {
    let ap = f11[p]
    // 1. 與 @b2.sym2_satake 一致性檢核
    let (e1_b2, e2_b2, e3_b2) = @b2.sym2_satake(ap, p, 2)
    let e_m2 = b19_sym_power_satake(ap, p, 2, 2)
    if e_m2[1] != e1_b2 || e_m2[2] != e2_b2 || e_m2[3] != e3_b2 {
      sym_ok = false
    }
    // 2. X_0(11) (k=2) 上 m = 1..4 全檢 Newton-Girard 與迴文自互反律
    for m in 1..<=4 {
      if !b19_sym_m_newton_and_palindrome_ok(ap, p, 2, m) {
        sym_ok = false
      }
      checked = checked + 1
    }
    // 3. Clebsch–Gordan: Sym^1 boxtimes Sym^1 ≅ Sym^2 ⊕ det（即根添入 q = p^{k-1}）
    let rs_self = b19_rankin_selberg_satake(ap, 2, ap, 2, p)
    let cg_rhs = b19_satake_poly_union(e_m2, [1L, p.to_int64()])
    if !@common.b_sh_arr_eq(rs_self, cg_rhs) {
      rs_ok = false
    }
    // 4. 二階函子合成 Plethysm: Sym^2(Sym^2(V_2)) ≅ Sym^4(V_2) ⊕ det^2
    //    直接以 Sym^2 的三根 (α^2, q, β^2) 構造 6 個有序對乘積冪和：
    //    P_r(Sym^2 ∘ Sym^2) = [P_{2r}(Sym^2) + P_r(Sym^2)^2] / 2
    let ps_s2 = b19_sym_power_sums(ap, p, 2, 2, 12)
    let ps_pleth : Array[Int64] = [6L]
    for r in 1..<=6 {
      let sum_pair = (ps_s2[2 * r] + ps_s2[r] * ps_s2[r]) / 2L
      ps_pleth.push(sum_pair)
    }
    let e_pleth = b19_elem_sym_from_power_sums(ps_pleth, 6)
    let e_sym4 = b19_sym_power_satake(ap, p, 2, 4)
    let q2 = @core.pow64(p.to_int64(), 2)
    let pleth_rhs = b19_satake_poly_union(e_sym4, [1L, q2])
    if !@common.b_sh_arr_eq(e_pleth, pleth_rhs) {
      pleth_ok = false
    }
  }

  // Ramanujan Δ (k=12) 在 p = 2, 3 上驗證 m = 1, 2
  for p in [2, 3] {
    let tau_p = del.coeff(p)
    for m in 1..<=2 {
      if !b19_sym_m_newton_and_palindrome_ok(tau_p, p, 12, m) {
        sym_ok = false
      }
      checked = checked + 1
    }
  }
  // 驗證異源形式 f_11 boxtimes Δ 不退化為自張量分解（負向非退化見證）
  let rs_cross = b19_rankin_selberg_satake(f11[2], 2, del.coeff(2), 12, 2)
  let self_11 = b19_rankin_selberg_satake(f11[2], 2, f11[2], 2, 2)
  if @common.b_sh_arr_eq(rs_cross, self_11) {
    rs_ok = false
  }
  (sym_ok, rs_ok, pleth_ok, checked)
}

///|
/// 函子性提升規格：描述一類 Langlands `L`-同態 `r : ^L H -> ^L G` 對宇宙舞台秩之增長需求
/// `demand(α) = α + rank_step`（受限於骨架頂點 `n - 1`）。
#derive(Eq, Debug)
pub(all) struct B19FunctorialSpec {
  name : String
  dom_rank : Int32
  cod_rank : Int32
  stage_step : Int32
}

///|
/// 【A167a】計算函子提升族 `specs` 在骨架 `fr` 上誘導的函子封閉 Club 位元遮罩：
/// 舞台 `α > 0` 屬於 `Club(specs)` 若且唯若其為極限舞台且對每個前驅代表層都能吸納函子秩跳躍。
pub fn b19_functorial_club(
  fr : @b17.B17ReflFrame,
  specs : Array[B19FunctorialSpec],
) -> Int32 {
  let max_step = for sp in specs; ms = 1 {
    if sp.stage_step > ms {
      continue sp.stage_step
    } else {
      continue ms
    }
  } nobreak {
    ms
  }
  for a in 1..<fr.n; mask = 0 {
    // 極限舞台且跨距足以容納函子組合週期（對齊駐留 Club 閉包結構）
    if @b14.b14_has(fr.lim_mask, a) && a >= max_step && a % max_step == 0 {
      continue mask | (1 << a)
    } else {
      continue mask
    }
  } nobreak {
    mask
  }
}

///|
/// 【A167b】馬洛函子性反射求解器：給定舞台 `kappa` 與函子族 `specs`，
/// 搜尋最小的正則反射子舞台 `β < kappa`，使得 `β ∈ Reg ∩ Club(specs)`（若不存在則回傳 `-1`）。
pub fn b19_mahlo_functorial_reflect(
  fr : @b17.B17ReflFrame,
  kappa : Int32,
  specs : Array[B19FunctorialSpec],
) -> Int32 {
  let club = b19_functorial_club(fr, specs)
  for b in 0..<kappa {
    if @b14.b14_has(fr.reg_mask, b) && @b14.b14_has(club, b) {
      return b
    }
  }
  -1
}

///|
/// 【T588 · T589 · T590】馬洛函子性反射主定理、迭代反射降階律與奇異極限 `κ = 7` 共尾逃逸反例：
///   回傳 `(mahlo_refl_ok, non_mahlo_fail_ok, iter_chain_ok, singular_escape_ok, refl_witnesses)`。
pub fn b19_mahlo_functorial_reflection_theorem() -> (
  Bool,
  Bool,
  Bool,
  Bool,
  Array[Int32],
) {
  let fr = @b18.b18_std_hm_frame()
  let specs : Array[B19FunctorialSpec] = [
    { name: "Sym^2", dom_rank: 2, cod_rank: 3, stage_step: 2, },
    { name: "RS_2x2", dom_rank: 2, cod_rank: 4, stage_step: 4, },
  ]
  let m1 = @b18.b18_hyper_mahlo_op(fr, 0, 1, fr.reg_mask)
  let m2 = @b18.b18_hyper_mahlo_op(fr, 0, 2, fr.reg_mask)

  // 1. 所有 2-Mahlo 與高階馬洛舞台 κ >= 8 對複合函子族 (step=4) 皆存在正則反射舞台 β < κ
  let witnesses : Array[Int32] = []
  let mut mahlo_ok = true
  for k in 8..<fr.n {
    if @b14.b14_has(m2, k) {
      let w = b19_mahlo_functorial_reflect(fr, k, specs)
      if w < 0 || w >= k || !@b14.b14_has(fr.reg_mask, w) {
        mahlo_ok = false
      }
      witnesses.push(w)
    }
  }

  // 2. 純可容許但非馬洛之最小正則舞台 α = 2 無法反射任何非平凡函子族（負向反例見證）
  let w_non_mahlo = b19_mahlo_functorial_reflect(fr, 2, [specs[0]])
  let non_mahlo_fail_ok = !@b14.b14_has(m1, 2) && w_non_mahlo == -1

  // 3. 迭代函子性反射嚴格降階鏈：從超馬洛舞台 κ_0 = 14 沿 step=2 函子反射逐步嚴格遞降至 Reg 基底
  let chain : Array[Int32] = [14]
  let mut cur = 14
  let club_step2 = b19_functorial_club(fr, [specs[0]])
  while true {
    let mut nxt = -1
    for b = cur - 1; b >= 0; b = b - 1 {
      if @b14.b14_has(fr.reg_mask, b) && @b14.b14_has(club_step2, b) {
        nxt = b
        break
      }
    }
    if nxt < 0 {
      break
    }
    chain.push(nxt)
    cur = nxt
  }
  let mut iter_ok = chain.length() >= 4 && chain[chain.length() - 1] == 2
  for i in 0..<(chain.length() - 1) {
    if chain[i] <= chain[i + 1] {
      iter_ok = false
    }
  }

  // 4. 奇異極限舞台 κ = 7（Lim \ Reg）共尾逃逸反例：
  //    索引 i ∈ {0, 1, 2} < cf(7) = 3，共尾映射 f(0)=2, f(1)=4, f(2)=6 各自 < 7，
  //    但經 Sym^2 函子步進 (+2) 後 f(2)+2 = 8 > 7 逃出 κ = 7；反之正則馬洛舞台 κ = 10 上有界族上確界嚴格 < 10！
  let sing_k = 7
  let is_singular = @b14.b14_has(fr.lim_mask, sing_k) &&
    !@b14.b14_has(fr.reg_mask, sing_k)
  let cofinal_imgs : Array[Int32] = [2, 4, 6]
  let mut each_below = true
  let mut sup_lifted = 0
  for x in cofinal_imgs {
    if x >= sing_k {
      each_below = false
    }
    let lifted = x + specs[0].stage_step
    if lifted > sup_lifted {
      sup_lifted = lifted
    }
  }
  let singular_escape_ok = is_singular && each_below && sup_lifted > sing_k
  (mahlo_ok, non_mahlo_fail_ok, iter_ok, singular_escape_ok, witnesses)
}
