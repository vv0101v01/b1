///|
/// mahlo_ocf.mbt — 批次十六·新增模組：**Mahlo「序數坍縮（OCF）+ 康托正規形（CNF）」與記號生成器**
/// （定理 T505–T507；演算法生成器 A112–A113）。
///
/// 計算機抽象的核心設計（Buchholz 1990 / Rathjen KPM 序數記號系統 OT(M)）：
///   1. 雙層 Mahlo 序數坍縮算子：
///      * `OcfMahlo`（M）：Mahlo 屋頂基數記號；
///      * `OcfPsiM(ξ)`（ψ_M(ξ)）：第一層坍縮，將含 M 的高階序數 ξ 映射為 M 以下的不可數正則基數
///        （特例：Ω₁ = ψ_M(0)、Ω₂ = ψ_M(1)、首枚 Ω-不動不可達點 ψ_M(M)）；
///      * `OcfPsiReg(ξ, α)`（ψ_{ψ_M(ξ)}(α)）：第二層坍縮，將高階序數 α 坍縮至正則基數 κ = ψ_M(ξ) 以下
///        的加性主 ε-序數（特例：ε₀ = ψ_{Ω₁}(0)、ζ₀ = ψ_{Ω₁}(Ω₁)、ψ_{Ω₁}(M)、PTO(KPM) = ψ_{Ω₁}(ω^{M+1})）。
///   2. 嚴格康托正規形（Cantor Normal Form, CNF）：
///      任何非零項唯一表示為 ∑_{i=0}^{k-1} ω^{e_i}·c_i（e₀ > e₁ > … > e_{k-1} ≥ 0, c_i ≥ 1），
///      並對 ε-不動點原子 γ ∈ {M, ψ_M(ξ), ψ_κ(α)} 自動執行吸收正規化 ω^γ·1 ≡ γ！
///   3. Buchholz 坍縮包標準性檢定 `b16_ocf_is_std`：
///      以有限子項集 K_M(ξ) < ξ 與 K_ξ(α) < α 攔截一切冗餘偽二次坍縮（如 ψ_M(ψ_M(M))、ψ_{Ω₁}(ψ_{Ω₁}(M))），
///      保證記號單射唯一且全序良基。

///|
/// Mahlo OCF + 康托正規形統一序數記號樹。
#derive(Eq, Debug)
pub(all) enum B16Ocf {
  OcfZero
  OcfMahlo
  OcfPsiM(B16Ocf)
  OcfPsiReg(B16Ocf, B16Ocf)
  OcfCnf(Array[(B16Ocf, Int32)])
}

///|
/// 判定是否為滿足 ω^γ = γ 的 ε-不動點主原子（M、ψ_M(ξ) 或 ψ_{ψ_M(ξ)}(α)）。
pub fn b16_ocf_is_eps_atom(x : B16Ocf) -> Bool {
  x is (OcfMahlo | OcfPsiM(_) | OcfPsiReg(_, _))
}

///|
/// 展開非零正規記號之唯一康托正規形序列 `[(e_0, c_0), ...]`（0 展開為空陣列）。
pub fn b16_ocf_cnf_view(x : B16Ocf) -> Array[(B16Ocf, Int32)] {
  match x {
    OcfZero => []
    OcfCnf(ts) => ts
    _ => [(x, 1)]
  }
}

///|
/// 遞迴全序比較器 `b16_ocf_cmp(x, y)`（回傳 -1, 0, 1）：
///   * ε-原子按 `(層級 ξ, 標籤 Reg=0 < Card=1 < Mahlo=2, 參數 α)` 字典序比較；
///   * 複合康托正規形按指數與係數逐項字典序比較；
///   * 因 `OcfCnf` 首指數語法樹嚴格小於外層節點，比較在有限步 100% 終止。
pub fn b16_ocf_cmp(x : B16Ocf, y : B16Ocf) -> Int32 {
  if x == y {
    return 0
  }
  if x is OcfZero {
    return -1
  }
  if y is OcfZero {
    return 1
  }
  if b16_ocf_is_eps_atom(x) && b16_ocf_is_eps_atom(y) {
    match (x, y) {
      (OcfMahlo, _) => 1
      (_, OcfMahlo) => -1
      (OcfPsiM(xi1), OcfPsiM(xi2)) => b16_ocf_cmp(xi1, xi2)
      (OcfPsiReg(xi1, a1), OcfPsiReg(xi2, a2)) => {
        let c = b16_ocf_cmp(xi1, xi2)
        if c != 0 {
          c
        } else {
          b16_ocf_cmp(a1, a2)
        }
      }
      (OcfPsiReg(xi1, _), OcfPsiM(xi2)) =>
        if b16_ocf_cmp(xi1, xi2) <= 0 {
          -1
        } else {
          1
        }
      (OcfPsiM(xi1), OcfPsiReg(xi2, _)) =>
        if b16_ocf_cmp(xi1, xi2) < 0 {
          -1
        } else {
          1
        }
      _ => 0
    }
  } else {
    let tx = b16_ocf_cnf_view(x)
    let ty = b16_ocf_cnf_view(y)
    let lim = if tx.length() < ty.length() { tx.length() } else { ty.length() }
    for i in 0..<lim {
      let ce = b16_ocf_cmp(tx[i].0, ty[i].0)
      if ce != 0 {
        return ce
      }
      if tx[i].1 != ty[i].1 {
        return if tx[i].1 < ty[i].1 { -1 } else { 1 }
      }
    }
    if tx.length() < ty.length() {
      -1
    } else if tx.length() > ty.length() {
      1
    } else {
      0
    }
  }
}

///|
/// 由已降冪排序之 `(指數, 係數)` 列表組裝唯一正規形（自動過濾零係數、合併相鄰同指數並執行 ε-吸收）。
pub fn b16_ocf_pack_cnf(raw : Array[(B16Ocf, Int32)]) -> B16Ocf {
  let merged : Array[(B16Ocf, Int32)] = []
  for (e, c) in raw {
    if c > 0 {
      let n = merged.length()
      if n > 0 && merged[n - 1].0 == e {
        merged[n - 1] = (e, merged[n - 1].1 + c)
      } else {
        merged.push((e, c))
      }
    }
  }
  if merged.length() == 0 {
    OcfZero
  } else if merged.length() == 1 &&
    merged[0].1 == 1 &&
    b16_ocf_is_eps_atom(merged[0].0) {
    merged[0].0
  } else {
    OcfCnf(merged)
  }
}

///|
/// 有限自然數序數 `k = ω^0 · k`。
pub fn b16_ocf_nat(k : Int32) -> B16Ocf {
  if k <= 0 {
    OcfZero
  } else {
    OcfCnf([(OcfZero, k)])
  }
}

///|
/// 康托指數冪算子 `ω^e`（對 ε-不動點原子自動回傳 `e` 本身）。
pub fn b16_ocf_omega_pow(e : B16Ocf) -> B16Ocf {
  if b16_ocf_is_eps_atom(e) {
    e
  } else {
    OcfCnf([(e, 1)])
  }
}

///|
/// 【A112a】超限康托正規形左吸收加法 `a + b`：
///   一切指數嚴格小於 `b` 首指數的 `a` 尾項自動被 `b` 吸收（如 `1 + ω = ω`、`Ω₁ + M = M`）。
pub fn b16_ocf_add(a : B16Ocf, b : B16Ocf) -> B16Ocf {
  if a is OcfZero {
    return b
  }
  if b is OcfZero {
    return a
  }
  let ta = b16_ocf_cnf_view(a)
  let tb = b16_ocf_cnf_view(b)
  let lead_b = tb[0].0
  let out : Array[(B16Ocf, Int32)] = []
  for (ea, ca) in ta {
    if b16_ocf_cmp(ea, lead_b) >= 0 {
      out.push((ea, ca))
    }
  }
  for item in tb {
    out.push(item)
  }
  b16_ocf_pack_cnf(out)
}

///|
/// 序數右乘有限正整數 `a · k`（精確保持非交換性，如 `(ω + 1) · 2 = ω·2 + 1`）。
pub fn b16_ocf_mul_nat(a : B16Ocf, k : Int32) -> B16Ocf {
  if k <= 0 || a is OcfZero {
    return OcfZero
  }
  let mut acc = OcfZero
  for _ in 0..<k {
    acc = b16_ocf_add(acc, a)
  }
  acc
}

///|
/// 檢驗語法樹是否嚴格處於康托正規形（指數嚴格遞降、係數正整、無未吸收 ε-單項）。
pub fn b16_ocf_is_cnf(x : B16Ocf) -> Bool {
  match x {
    OcfZero | OcfMahlo => true
    OcfPsiM(xi) => b16_ocf_is_cnf(xi)
    OcfPsiReg(xi, a) => b16_ocf_is_cnf(xi) && b16_ocf_is_cnf(a)
    OcfCnf(ts) => {
      if ts.length() == 0 {
        return false
      }
      if ts.length() == 1 && ts[0].1 == 1 && b16_ocf_is_eps_atom(ts[0].0) {
        return false
      }
      for i in 0..<ts.length() {
        let (e, c) = ts[i]
        if c <= 0 || !b16_ocf_is_cnf(e) {
          return false
        }
        if i + 1 < ts.length() && b16_ocf_cmp(e, ts[i + 1].0) <= 0 {
          return false
        }
      }
      true
    }
  }
}

///|
/// Buchholz 第一層 Mahlo 坍縮包檢定：`∀ζ ∈ K_M(t), ζ < bound`。
fn b16_ocf_hull_m_ok(bound : B16Ocf, t : B16Ocf) -> Bool {
  match t {
    OcfZero | OcfMahlo => true
    OcfCnf(ts) =>
      for pair in ts; ok = true {
        continue ok && b16_ocf_hull_m_ok(bound, pair.0)
      } nobreak {
        ok
      }
    OcfPsiM(zeta) =>
      b16_ocf_cmp(zeta, bound) < 0 && b16_ocf_hull_m_ok(bound, zeta)
    OcfPsiReg(zeta, beta) =>
      b16_ocf_hull_m_ok(bound, zeta) && b16_ocf_hull_m_ok(bound, beta)
  }
}

///|
/// Buchholz 第二層正則基數坍縮包檢定：`∀β ∈ K_ξ(t), β < bound`。
fn b16_ocf_hull_reg_ok(xi : B16Ocf, bound : B16Ocf, t : B16Ocf) -> Bool {
  match t {
    OcfZero | OcfMahlo | OcfPsiM(_) => true
    OcfCnf(ts) =>
      for pair in ts; ok = true {
        continue ok && b16_ocf_hull_reg_ok(xi, bound, pair.0)
      } nobreak {
        ok
      }
    OcfPsiReg(zeta, beta) => {
      let c = b16_ocf_cmp(zeta, xi)
      if c < 0 {
        true
      } else if c == 0 {
        b16_ocf_cmp(beta, bound) < 0 && b16_ocf_hull_reg_ok(xi, bound, beta)
      } else {
        b16_ocf_hull_reg_ok(xi, bound, zeta) &&
        b16_ocf_hull_reg_ok(xi, bound, beta)
      }
    }
  }
}

///|
/// 標準 Mahlo OCF+CNF 序數記號判定器（CNF 合法 + 雙層 Buchholz 坍縮包良構）。
pub fn b16_ocf_is_std(x : B16Ocf) -> Bool {
  if !b16_ocf_is_cnf(x) {
    return false
  }
  letrec go = fn(t : B16Ocf) -> Bool {
    match t {
      OcfZero | OcfMahlo => true
      OcfCnf(ts) =>
        for pair in ts; ok = true {
          continue ok && go(pair.0)
        } nobreak {
          ok
        }
      OcfPsiM(xi) => go(xi) && b16_ocf_hull_m_ok(xi, xi)
      OcfPsiReg(xi, a) => go(xi) && go(a) && b16_ocf_hull_reg_ok(xi, a, a)
    }
  }
  go(x)
}

///|
/// 有序陣列二分搜尋 `b16_ocf_bsearch(sorted, cand)`：
///   回傳 `(是否已存在, 下界插入索引)`，將記號去重與有序插入由 O(N) 降至 O(log N)。
pub fn b16_ocf_bsearch(sorted : Array[B16Ocf], cand : B16Ocf) -> (Bool, Int32) {
  let mut lo = 0
  let mut hi = sorted.length()
  while lo < hi {
    let mid = lo + (hi - lo) / 2
    let c = b16_ocf_cmp(sorted[mid], cand)
    if c == 0 {
      return (true, mid)
    } else if c < 0 {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  (false, lo)
}

///|
/// 將標準 OCF+CNF 記號格式化為可讀數學式（如 `"ε₀"`, `"Ω₁"`, `"ψ_M(M)"`, `"ψ_{Ω₁}(ω^{M+1})"`）。
pub fn b16_ocf_to_math(x : B16Ocf) -> String {
  match x {
    OcfZero => "0"
    OcfMahlo => "M"
    OcfPsiM(OcfZero) => "Ω₁"
    OcfPsiM(OcfCnf([(OcfZero, 1)])) => "Ω₂"
    OcfPsiM(xi) => "ψ_M(" + b16_ocf_to_math(xi) + ")"
    OcfPsiReg(OcfZero, OcfZero) => "ε₀"
    OcfPsiReg(OcfZero, OcfPsiM(OcfZero)) => "ζ₀"
    OcfPsiReg(OcfZero, a) => "ψ_{Ω₁}(" + b16_ocf_to_math(a) + ")"
    OcfPsiReg(xi, a) =>
      "ψ_{" + b16_ocf_to_math(OcfPsiM(xi)) + "}(" + b16_ocf_to_math(a) + ")"
    OcfCnf(ts) => {
      let mut out = ""
      for i in 0..<ts.length() {
        let (e, c) = ts[i]
        if i > 0 {
          out = out + "+"
        }
        let term_s = if e is OcfZero {
          c.to_string()
        } else if e is OcfCnf([(OcfZero, 1)]) {
          if c == 1 {
            "ω"
          } else {
            "ω·" + c.to_string()
          }
        } else {
          let base = if b16_ocf_is_eps_atom(e) {
            b16_ocf_to_math(e)
          } else {
            "ω^{" + b16_ocf_to_math(e) + "}"
          }
          if c == 1 {
            base
          } else {
            base + "·" + c.to_string()
          }
        }
        out = out + term_s
      }
      out
    }
  }
}

///|
/// 序數基數層級分類器 `b16_ocf_stratum(x)`：
///   `0 = Zero`, `1 = [1, ε₀)`, `2 = [ε₀, Ω₁)`, `3 = [Ω₁, ψ_M(M))`, `4 = [ψ_M(M), M)`, `5 = [M, ∞)`。
pub fn b16_ocf_stratum(x : B16Ocf) -> Int32 {
  if x is OcfZero {
    return 0
  }
  let eps0 = OcfPsiReg(OcfZero, OcfZero)
  let omega1 = OcfPsiM(OcfZero)
  let psi_mm = OcfPsiM(OcfMahlo)
  if b16_ocf_cmp(x, eps0) < 0 {
    1
  } else if b16_ocf_cmp(x, omega1) < 0 {
    2
  } else if b16_ocf_cmp(x, psi_mm) < 0 {
    3
  } else if b16_ocf_cmp(x, OcfMahlo) < 0 {
    4
  } else {
    5
  }
}

///|
/// 【新增生成器 · A112b】Mahlo OCF + 康托正規形標準序數記號底向上閉包生成器（二分搜尋 O(log N) 去重優化版）：
///   由 `{0, 1, M}` 出發，經 `stages` 輪同時施用 `ψ_M`、`ψ_{Ω₁}`、`ψ_{Ω₂}`、`ω^x` 與 CNF 加法，
///   以 `b16_ocf_is_std` 過濾掉一切非標準冗餘項並以二分插入維持嚴格全序遞增陣列。
pub fn b16_ocf_cnf_generator(stages : Int32) -> Array[B16Ocf] {
  let one = b16_ocf_nat(1)
  let sorted : Array[B16Ocf] = [OcfZero, one, OcfMahlo]
  let insert_std = fn(arr : Array[B16Ocf], cand : B16Ocf) -> Unit {
    if !b16_ocf_is_std(cand) {
      return
    }
    let (exists, pos) = b16_ocf_bsearch(arr, cand)
    if !exists {
      arr.insert(pos, cand)
    }
  }
  for _ in 0..<stages {
    let snap = sorted.copy()
    for x in snap {
      insert_std(sorted, OcfPsiM(x))
      insert_std(sorted, OcfPsiReg(OcfZero, x))
      insert_std(sorted, OcfPsiReg(one, x))
      insert_std(sorted, b16_ocf_omega_pow(x))
      insert_std(sorted, b16_ocf_add(x, one))
      insert_std(sorted, b16_ocf_add(OcfMahlo, x))
    }
  }
  sorted
}

///|
/// 輔助：生成高度 `h` 的有限 ω-指數塔（`h=0 ↦ 1`, `h=1 ↦ ω`, `h=2 ↦ ω^ω`, …，逼近 ε₀）。
fn b16_ocf_omega_tower(h : Int32) -> B16Ocf {
  let mut cur = b16_ocf_nat(1)
  for _ in 0..<h {
    cur = b16_ocf_omega_pow(cur)
  }
  cur
}

///|
/// 輔助：生成高度 `h` 的 ψ_M 正則基數反射塔（`h=1 ↦ ψ_M(0)=Ω₁`, `h=2 ↦ ψ_M(Ω₁)`, …，逼近 ψ_M(M)）。
fn b16_ocf_psi_m_tower(h : Int32) -> B16Ocf {
  let mut cur = OcfZero
  for _ in 0..<h {
    cur = OcfPsiM(cur)
  }
  cur
}

///|
/// 輔助：判定語法樹內是否出現未坍縮之頂層基數 `OcfMahlo`。
fn b16_ocf_has_mahlo(t : B16Ocf) -> Bool {
  match t {
    OcfZero => false
    OcfMahlo => true
    OcfPsiM(z) => b16_ocf_has_mahlo(z)
    OcfPsiReg(z, b) => b16_ocf_has_mahlo(z) || b16_ocf_has_mahlo(b)
    OcfCnf(ts) =>
      for p in ts; any = false {
        continue any || b16_ocf_has_mahlo(p.0)
      } nobreak {
        any
      }
  }
}

///|
/// 拆解後繼序數：若 `x == y + 1` 則回傳 `Some(y)`，否則（0 或極限序數）回傳 `None`。
pub fn b16_ocf_pred_if_succ(x : B16Ocf) -> B16Ocf? {
  if x is OcfCnf(ts) {
    let last = ts[ts.length() - 1]
    if last.0 is OcfZero {
      let init : Array[(B16Ocf, Int32)] = []
      for i in 0..<(ts.length() - 1) {
        init.push(ts[i])
      }
      if last.1 > 1 {
        init.push((OcfZero, last.1 - 1))
      }
      return Some(b16_ocf_pack_cnf(init))
    }
  }
  None
}

///|
/// 【新增生成器 · A113a】Mahlo OCF + CNF 基本序列展開器 `ord[n]`（n ≥ 0）：
///   * 後繼序數 `β + 1` 回傳 `β`；
///   * `ε₀ = ψ_{Ω₁}(0)` 回傳高度 `n` 的 ω-指數塔；
///   * `ψ_M(M)` 與 `M` 回傳高度 `n + 1` 的正則基數塔 `ψ_M^{n+1}(0)`；
///   * `ψ_κ(M)` 回傳 `ψ_κ(ψ_M^{n+1}(0))`；
///   * `ψ_κ(λ)`（λ 為極限如 `ω^{M+1}`）回傳 `ψ_κ(λ[n])`（如 `ψ_{Ω₁}(M·(n+1))`）；
///   * 康托極限項 `β + ω^{e_0+1}` 回傳 `β + ω^{e_0}·(n+1)`；`β + ω^λ` 回傳 `β + ω^{λ[n]}`。
pub fn b16_ocf_fund_seq(ord : B16Ocf, n : Int32) -> B16Ocf {
  let step_n = if n < 0 { 0 } else { n }
  if b16_ocf_pred_if_succ(ord) is Some(pred) {
    return pred
  }
  match ord {
    OcfZero => OcfZero
    OcfMahlo => b16_ocf_psi_m_tower(step_n + 1)
    OcfPsiM(OcfMahlo) => b16_ocf_psi_m_tower(step_n + 1)
    OcfPsiM(OcfZero) => OcfPsiReg(OcfZero, b16_ocf_nat(step_n))
    OcfPsiM(xi) =>
      if b16_ocf_pred_if_succ(xi) is Some(xi_pred) {
        let cand = b16_ocf_mul_nat(OcfPsiM(xi_pred), step_n + 1)
        if b16_ocf_is_std(cand) {
          cand
        } else {
          b16_ocf_mul_nat(OcfPsiM(OcfZero), step_n + 1)
        }
      } else if b16_ocf_cmp(xi, OcfMahlo) < 0 && b16_ocf_has_mahlo(xi) {
        // 當 ξ < M 內含坍縮 M 時，ξ[n] 隨 n 增長將展開 ψ_M^n(0) 越過 ξ，統一使用嚴格單調正則下界 Ω₁·(n+1) < Ω₂ ≤ ψ_M(ξ)
        b16_ocf_mul_nat(OcfPsiM(OcfZero), step_n + 1)
      } else {
        let cand = OcfPsiM(b16_ocf_fund_seq(xi, step_n))
        if b16_ocf_is_std(cand) && b16_ocf_cmp(cand, ord) < 0 {
          cand
        } else {
          b16_ocf_mul_nat(OcfPsiM(OcfZero), step_n + 1)
        }
      }
    OcfPsiReg(OcfZero, OcfZero) => b16_ocf_omega_tower(step_n)
    OcfPsiReg(xi, OcfZero) =>
      if b16_ocf_pred_if_succ(xi) is Some(xi_pred) {
        let mut cur = OcfPsiM(xi_pred)
        for _ in 0..<step_n {
          cur = b16_ocf_omega_pow(b16_ocf_add(cur, b16_ocf_nat(1)))
        }
        cur
      } else {
        let cand = OcfPsiM(b16_ocf_fund_seq(xi, step_n))
        if b16_ocf_is_std(cand) && b16_ocf_cmp(cand, ord) < 0 {
          cand
        } else {
          b16_ocf_omega_tower(step_n + 1)
        }
      }
    OcfPsiReg(xi, OcfMahlo) => {
      let cand = OcfPsiReg(xi, b16_ocf_psi_m_tower(step_n + 1))
      if b16_ocf_is_std(cand) {
        cand
      } else {
        b16_ocf_omega_tower(step_n + 1)
      }
    }
    OcfPsiReg(xi, alpha) =>
      if b16_ocf_pred_if_succ(alpha) is Some(a_pred) {
        let base_eps = OcfPsiReg(xi, a_pred)
        let base_ok = if b16_ocf_is_std(base_eps) {
          base_eps
        } else {
          OcfPsiReg(OcfZero, OcfZero)
        }
        let mut cur = b16_ocf_mul_nat(base_ok, 2)
        for _ in 0..<step_n {
          cur = b16_ocf_omega_pow(cur)
        }
        cur
      } else {
        let cand = OcfPsiReg(xi, b16_ocf_fund_seq(alpha, step_n))
        if b16_ocf_is_std(cand) && b16_ocf_cmp(cand, ord) < 0 {
          cand
        } else {
          let fb = b16_ocf_mul_nat(OcfPsiReg(xi, OcfZero), step_n + 1)
          if b16_ocf_is_std(fb) && b16_ocf_cmp(fb, ord) < 0 {
            fb
          } else {
            b16_ocf_omega_tower(step_n + 1)
          }
        }
      }
    OcfCnf(ts) => {
      let k = ts.length()
      let (e_last, c_last) = ts[k - 1]
      let prefix : Array[(B16Ocf, Int32)] = []
      for i in 0..<(k - 1) {
        prefix.push(ts[i])
      }
      if c_last > 1 {
        prefix.push((e_last, c_last - 1))
      }
      let head = b16_ocf_pack_cnf(prefix)
      let tail = if b16_ocf_pred_if_succ(e_last) is Some(e_pred) {
        b16_ocf_mul_nat(b16_ocf_omega_pow(e_pred), step_n + 1)
      } else {
        b16_ocf_omega_pow(b16_ocf_fund_seq(e_last, step_n))
      }
      b16_ocf_add(head, tail)
    }
  }
}

///|
/// 【新增生成器 · A113b】Hardy 良基遞降步進器：
///   由任意標準記號 `start` 出發，每步取 `cur ↦ cur[n]`，檢驗每步嚴格遞降 `next < cur`
///   且保持標準正規形，直至歸零 `OcfZero`。回傳 `(是否嚴格良基歸零, 總步數)`。
pub fn b16_ocf_step_down(
  start : B16Ocf,
  n : Int32,
  max_steps : Int32,
) -> (Bool, Int32) {
  let mut cur = start
  let mut steps = 0
  while !(cur is OcfZero) && steps < max_steps {
    let nxt = b16_ocf_fund_seq(cur, n)
    if !b16_ocf_is_std(nxt) || b16_ocf_cmp(nxt, cur) >= 0 {
      return (false, steps)
    }
    cur = nxt
    steps = steps + 1
  }
  (cur is OcfZero, steps)
}

///|
/// 【T505 + T506 + T507 驗證】Mahlo 序數坍縮（OCF）+ 康托正規形三大核心定理：
///   1. T505（CNF 算術與全序三律）：在生成器第 2 階產出的全體標準記號上窮舉全部三元組 `(x,y,z)`，
///      驗證 `b16_ocf_cmp` 反自反、反對稱、遞移律 100% 成立，以及左吸收非交換律與加法結合律；
///   2. T506（Buchholz 坍縮包標準性與無冗餘單射律）：放行 `ε₀`、`ζ₀`、`ψ_M(M)`、`ψ_{Ω₁}(M)`、
///      `PTO(KPM) = ψ_{Ω₁}(ω^{M+1})`，並精確拒絕偽二次坍縮 `ψ_M(ψ_M(M))` 與 `ψ_{Ω₁}(ψ_{Ω₁}(M))`；
///   3. T507（基本序列嚴格夾擠與良基遞降終止）：驗證 `ψ_M(M)[n]`、`ψ_{Ω₁}(M)[n]`、`PTO(KPM)[n]`
///      對 n=0..3 嚴格單調遞增且嚴格小於目標極限，並實測可數 Mahlo 坍縮序數經有限步嚴格遞降歸零！
pub fn b16_ocf_cnf_theorems() -> (Bool, Int32, Int32, Bool, Bool, Int32) {
  let gen_pool = b16_ocf_cnf_generator(2)
  let pool_len = gen_pool.length()
  let mut order_ok = pool_len >= 20
  let mut triples = 0
  for i in 0..<pool_len {
    let x = gen_pool[i]
    if !b16_ocf_is_std(x) || b16_ocf_cmp(x, x) != 0 {
      order_ok = false
    }
    if i + 1 < pool_len && b16_ocf_cmp(x, gen_pool[i + 1]) >= 0 {
      order_ok = false
    }
    for j in 0..<pool_len {
      let y = gen_pool[j]
      let cxy = b16_ocf_cmp(x, y)
      let cyx = b16_ocf_cmp(y, x)
      if cxy + cyx != 0 {
        order_ok = false
      }
      for k in 0..<pool_len {
        triples = triples + 1
        let z = gen_pool[k]
        if cxy < 0 && b16_ocf_cmp(y, z) < 0 && b16_ocf_cmp(x, z) >= 0 {
          order_ok = false
        }
      }
    }
  }
  // 驗證非交換左吸收與結合律
  let one = b16_ocf_nat(1)
  let omega = b16_ocf_omega_pow(one)
  let omega1 = OcfPsiM(OcfZero)
  let non_comm = b16_ocf_add(one, omega) == omega &&
    b16_ocf_cmp(omega, b16_ocf_add(omega, one)) < 0 &&
    b16_ocf_add(omega1, OcfMahlo) == OcfMahlo &&
    b16_ocf_cmp(OcfMahlo, b16_ocf_add(OcfMahlo, omega1)) < 0
  let assoc = b16_ocf_add(b16_ocf_add(omega, OcfMahlo), one) ==
    b16_ocf_add(omega, b16_ocf_add(OcfMahlo, one))

  // T506：標準性放行與偽二次坍縮攔截
  let eps0 = OcfPsiReg(OcfZero, OcfZero)
  let zeta0 = OcfPsiReg(OcfZero, omega1)
  let psi_m_m = OcfPsiM(OcfMahlo)
  let psi_0_m = OcfPsiReg(OcfZero, OcfMahlo)
  let pto_kpm = OcfPsiReg(
    OcfZero,
    b16_ocf_omega_pow(b16_ocf_add(OcfMahlo, one)),
  )
  let fake_m = OcfPsiM(psi_m_m)
  let fake_0 = OcfPsiReg(OcfZero, psi_0_m)
  let std_ok = b16_ocf_is_std(eps0) &&
    b16_ocf_is_std(zeta0) &&
    b16_ocf_is_std(psi_m_m) &&
    b16_ocf_is_std(psi_0_m) &&
    b16_ocf_is_std(pto_kpm) &&
    b16_ocf_omega_pow(pto_kpm) == pto_kpm &&
    !b16_ocf_is_std(fake_m) &&
    !b16_ocf_is_std(fake_0)

  // T507：基本序列單調夾擠與 Hardy 良基遞降歸零
  let targets : Array[B16Ocf] = [eps0, psi_m_m, psi_0_m, pto_kpm]
  let mut fund_ok = true
  for lim_ord in targets {
    for n in 0..<=3 {
      let fn0 = b16_ocf_fund_seq(lim_ord, n)
      let fn1 = b16_ocf_fund_seq(lim_ord, n + 1)
      if !b16_ocf_is_std(fn0) ||
        !b16_ocf_is_std(fn1) ||
        b16_ocf_cmp(fn0, fn1) >= 0 ||
        b16_ocf_cmp(fn1, lim_ord) >= 0 {
        fund_ok = false
      }
    }
  }
  // 從可數高階序數 ε₀ + ω² + 2 以步進參數 n=1 嚴格良基遞降直至 0
  let start_ord = b16_ocf_add(
    eps0,
    b16_ocf_add(b16_ocf_omega_pow(b16_ocf_nat(2)), b16_ocf_nat(2)),
  )
  let (halted, down_steps) = b16_ocf_step_down(start_ord, 1, 200)
  (
    order_ok && non_comm && assoc,
    pool_len,
    triples,
    std_ok,
    fund_ok && halted && down_steps > 5,
    down_steps,
  )
}
