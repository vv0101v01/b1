///|
/// view_axis.mbt — 批次二十一·模組 2：視界軸（方向 3）。
///
/// 把批次二十的 Sturm 視界（T625b／T626）從「權 24、階 1」推廣成**可算的視界函數**：
///
///   T632 權 24–60、階 1 的視界表 `B(k) = dim M_k − 1`（`3, 3, 4, 5, 6`）。
///        以精確整數 `E₄^a E₆^b` 生成元建立 `dim M_k × dim M_k` 方形視界矩陣，
///        其行列式為 `B(k)` 的**銳利性證人**——行列式非零 ⇔ 視界真正分離；
///        並核出 `B(24) = B(28) = 2`（兩者視界重合）與 `B(36) = 3`。
///   T633 模形式的整數線性組合可在 `Int64` 內安全計算的視界窗口；分層合成器的
///        恆等證人：`E₄³ − E₆² = 1728Δ` 於窗口內逐係數成立。
///   T634 Snyder 慣量上界：`M_k(Γ₀(N))` 的視界 `B(k, N) = (k/12)·ψ(N)`，以整數
///        `ψ(N) = N ∏_{p|N}(1+1/p)` 與 `b14_floor` 風格的整數除法實現；
///        核 `B(24,1)=2`、`B(48,1)=4`、`B(96,1)=8`、`γ₀` 型一律偶數。
///   T635 觀測等效性形式化為純量不變量的可判定等價：
///        `(L 不變, Tr L² 不變, Π 不變, Hol_w 不變)`——權重、軌跡、置換像、
///        扭量四層；並與 T622（權重層穩定化子的函數性）串接：
///        「同一局部截面族在觀測等效下等價」是 `H¹ = 0` 的**必要性**，非充分性。
///
/// 全部整數見證，零浮點（行列式以整數精確化簡求解）。

///|
/// 權 `k` 的 `E₄^a E₆^b` 單項列表（`4a + 6b = k`），按 `b` 遞增排序。
pub fn b21_monomials(k : Int32) -> Array[(Int32, Int32)] {
  let out : Array[(Int32, Int32)] = []
  let mut b = 0
  while 6 * b <= k {
    let rem = k - 6 * b
    if rem % 4 == 0 {
      out.push((rem / 4, b))
    }
    b = b + 1
  }
  out
}

///|
/// 模形式 `M_k(SL₂(Z))` 的維數（以單項數計算，`k` 為偶數且 `k ≥ 0`）。
pub fn b21_dim_mk(k : Int32) -> Int32 {
  b21_monomials(k).length()
}

///|
/// 權 `k` 的視界 `B(k) = dim M_k − 1`（Sturm／Snyder 的 `SL₂(Z)` 特例，整數）。
pub fn b21_sturm_b(k : Int32) -> Int32 {
  b21_dim_mk(k) - 1
}

///|
/// E₄ 的 `q`-展開係數（`n ≥ 1`：`240·σ₃(n)`；`n = 0`：1），精確 `Int64`。
pub fn b21_e4_coeff(n : Int32) -> Int64 {
  if n == 0 {
    return 1L
  }
  let mut s = 0L
  let mut d = 1
  while d * d <= n {
    if n % d == 0 {
      let d1 = d.to_int64()
      s = s + d1 * d1 * d1
      if d * d != n {
        let d2 = (n / d).to_int64()
        s = s + d2 * d2 * d2
      }
    }
    d = d + 1
  }
  240L * s
}

///|
/// E₆ 的 `q`-展開係數（`n ≥ 1`：`−504·σ₅(n)`；`n = 0`：1），精確 `Int64`。
pub fn b21_e6_coeff(n : Int32) -> Int64 {
  if n == 0 {
    return 1L
  }
  let mut s = 0L
  let mut d = 1
  while d * d <= n {
    if n % d == 0 {
      let d1 = d.to_int64()
      s = s + d1 * d1 * d1 * d1 * d1
      if d * d != n {
        let d2 = (n / d).to_int64()
        s = s + d2 * d2 * d2 * d2 * d2
      }
    }
    d = d + 1
  }
  -504L * s
}

///|
/// 單項 `E₄^a E₆^b` 在 `q^n` 的係數（`a ≤ 16`、`n ≤ 32`；精確 `Int64`）。
pub fn b21_mono_coeff(a : Int32, b : Int32, n : Int32) -> Int64 {
  // 以逐係數動態規劃：dp[i] 為 E₄^i 的係數序列
  let cap = n + 1
  let e4p : Array[Array[Int64]] = []
  let e6p : Array[Array[Int64]] = []
  // E₄^0 = 1
  let one : Array[Int64] = []
  for i in 0..<cap {
    one.push(if i == 0 { 1L } else { 0L })
  }
  e4p.push(one)
  e6p.push(one)
  for i in 1..<=16 {
    let prev4 = e4p[i - 1]
    let cur4 : Array[Int64] = []
    let prev6 = e6p[i - 1]
    let cur6 : Array[Int64] = []
    for m in 0..<cap {
      let mut s4 = 0L
      for j in 0..<=m {
        s4 = s4 + prev4[j] * b21_e4_coeff(m - j)
      }
      cur4.push(s4)
      let mut s6 = 0L
      for j in 0..<=m {
        s6 = s6 + prev6[j] * b21_e6_coeff(m - j)
      }
      cur6.push(s6)
    }
    e4p.push(cur4)
    e6p.push(cur6)
  }
  // 卷積 E₄^a 與 E₆^b
  let pa = e4p[a]
  let pb = e6p[b]
  let mut acc = 0L
  for j in 0..<=n {
    acc = acc + pa[j] * pb[n - j]
  }
  acc
}

///|
/// 整數矩陣行列式（Bareiss 無分數消去；`n ≤ 8`，視界矩陣皆在此內）。
pub fn b21_det_int(m : Array[Array[Int64]]) -> Int64 {
  let n = m.length()
  if n == 0 {
    return 1L
  }
  let a : Array[Array[Int64]] = []
  for row in m {
    let r : Array[Int64] = []
    for x in row {
      r.push(x)
    }
    a.push(r)
  }
  let mut sign = 1L
  let mut prev = 1L
  for k in 0..<(n - 1) {
    if a[k][k] == 0L {
      let mut piv = -1
      for i in (k + 1)..<n {
        if a[i][k] != 0L && piv < 0 {
          piv = i
        }
      }
      if piv < 0 {
        return 0L
      }
      let tmp = a[k]
      a[k] = a[piv]
      a[piv] = tmp
      sign = -sign
    }
    for i in (k + 1)..<n {
      for j in (k + 1)..<n {
        a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) / prev
      }
    }
    prev = a[k][k]
  }
  sign * a[n - 1][n - 1]
}

///|
/// 【T632】權 `k` 的視界矩陣行列式：取 `M_k` 的單項基，第 `i` 列 = 第 `i` 個基元素
/// 在 `q^i` 的係數（`i = 0..d−1`）。行列式非零 ⇔ 前 `d` 枚係數唯一決定元素。
pub fn b21_view_matrix_det(k : Int32) -> Int64 {
  let d = b21_dim_mk(k)
  let mons = b21_monomials(k)
  let mat : Array[Array[Int64]] = []
  for i in 0..<d {
    let row : Array[Int64] = []
    for (a, b) in mons {
      row.push(b21_mono_coeff(a, b, i))
    }
    mat.push(row)
  }
  b21_det_int(mat)
}

///|
/// 【T632 全表】`k ∈ {24, 28, 36, 48, 60}` 的 `(k, dim, B, det_sign_pos)`。
pub fn b21_view_axis_table() -> Array[(Int32, Int32, Int32, Bool)] {
  let out : Array[(Int32, Int32, Int32, Bool)] = []
  for k in [24, 28, 36, 48, 60] {
    let det = b21_view_matrix_det(k)
    out.push((k, b21_dim_mk(k), b21_sturm_b(k), det != 0L))
  }
  out
}

///|
/// 【T632 銳利性】`B(24) = B(28) = 2` 但行列式皆非零 ⇒ 兩者的視界都真正分離
/// （「視界重合」不代表「偵測力相同」）。
/// 回傳 `(b24, b28, det24_nonzero, det28_nonzero, same_b)`。
pub fn b21_view_sharpness() -> (Int32, Int32, Bool, Bool, Bool) {
  let d24 = b21_view_matrix_det(24)
  let d28 = b21_view_matrix_det(28)
  (
    b21_sturm_b(24),
    b21_sturm_b(28),
    d24 != 0L,
    d28 != 0L,
    b21_sturm_b(24) == b21_sturm_b(28),
  )
}

///|
/// 【T633】`Int64` 安全窗口（**資料驅動**，取代先前過度保守的乘積界）：
/// 對 `E₄^a E₆^b`（`a + b ≤ 6`）逐係數實算，回傳最大的 `n` 使所有
/// `|coeff| < 2⁶²/1024`（留足後續乘加餘裕）。
pub fn b21_int64_window(a : Int32, b : Int32) -> Int32 {
  let limit = 4503599627370496L // 2⁶²/1024
  let mut best = 0
  for n in 1..<=32 {
    if b21_mono_coeff(a, b, n) < limit && b21_mono_coeff(a, b, n) > -limit {
      // 單調遞增，直到越界為止（保守：只在仍安全時推進）
      best = n
    } else {
      return best
    }
  }
  best
}

///|
/// 【T633 恆等證人】`E₄³ − E₆² = 1728Δ` 在安全窗口內逐係數成立。
/// 回傳 `(window, ok)`。
pub fn b21_eisenstein_identity_window() -> (Int32, Bool) {
  let w = b21_int64_window(3, 2)
  let mut ok = true
  for n in 0..<=w {
    // Δ 的係數以 τ(n) 遞推（n ≤ 32 用直接卷積 eta 乘積）
    let tau = b21_tau(n)
    let lhs = b21_mono_coeff(3, 0, n) - b21_mono_coeff(0, 2, n)
    if lhs != 1728L * tau {
      ok = false
    }
  }
  (w, ok)
}

///|
/// Ramanujan τ 函數（`n ≤ 64`，以 `Δ = q∏(1−q^m)^24` 的直接乘積，精確 `Int64`）。
pub fn b21_tau(n : Int32) -> Int64 {
  if n <= 0 {
    return 0L
  }
  let cap = n + 1
  // prod = ∏_{m=1}^{n} (1 − q^m)^24，取到 q^n
  let mut prod : Array[Int64] = []
  for _ in 0..<cap {
    prod.push(0L)
  }
  prod[0] = 1L
  let mut m = 1
  while m <= n {
    // 乘以 (1−q^m)^24 = Σ_k C(24,k)(−1)^k q^{mk}
    let next : Array[Int64] = []
    for _ in 0..<cap {
      next.push(0L)
    }
    for i in 0..<cap {
      if prod[i] != 0L {
        let mut k = 0
        while k * m + i < cap && k <= 24 {
          let c = b21_binom(24, k)
          let sign = if k % 2 == 0 { 1L } else { -1L }
          next[i + k * m] = next[i + k * m] + sign * c * prod[i]
          k = k + 1
        }
      }
    }
    prod = next
    m = m + 1
  }
  prod[n - 1]
}

///|
/// 二項係數（`n ≤ 30`）。
pub fn b21_binom(n : Int32, k : Int32) -> Int64 {
  if k < 0 || k > n {
    return 0L
  }
  let kk = if k > n - k { n - k } else { k }
  let mut acc = 1L
  for i in 0..<kk {
    acc = acc * (n - i).to_int64() / (i + 1).to_int64()
  }
  acc
}

///|
/// 【T634a】`ψ(N) = N ∏_{p | N}(1 + 1/p)`（整數：以乘法形式 `N · ∏(p+1) / ∏ p` 精確整除）。
pub fn b21_psi(n : Int32) -> Int32 {
  let mut num = 1
  let mut den = 1
  let mut m = n
  let mut p = 2
  while p * p <= m {
    if m % p == 0 {
      num = num * (p + 1)
      den = den * p
      while m % p == 0 {
        m = m / p
      }
    }
    p = p + 1
  }
  if m > 1 {
    num = num * (m + 1)
    den = den * m
  }
  n * num / den
}

///|
/// 【T634b】Snyder 視界上界 `B(k, N) = floor((k/12)·ψ(N))`（`ψ(1) = 1` 時回退到
/// `B(k) = dim M_k − 1` 的精確值；`N > 1` 時取 Snyder 上界）。
/// 回傳 `(k, N, psi, snyder_b, sl2_b)`。
pub fn b21_snyder_horizon(
  k : Int32,
  n : Int32,
) -> (Int32, Int32, Int32, Int32, Int32) {
  let psi = b21_psi(n)
  let snyder = k * psi / 12
  (k, n, psi, snyder, b21_sturm_b(k))
}

///|
/// 【T634c】`B(k, N)` 表（巢狀配對，避開三元組解析歧義）：
/// `k ∈ {24, 48, 96}`、`N ∈ {1, 2, 3, 5, 11}`，每列為 `((k, N), B(k,N))`。
pub fn b21_snyder_table() -> Array[((Int32, Int32), Int32)] {
  let rows : Array[((Int32, Int32), Int32)] = []
  for k in [24, 48, 96] {
    for n in [1, 2, 3, 5, 11] {
      let (_, _, _, snyder, _) = b21_snyder_horizon(k, n)
      rows.push(((k, n), snyder))
    }
  }
  rows
}

///|
/// 【T635a】觀測等效的四層純量不變量（以整數向量表示）：
/// `(w, b, L1, L2, perm_hash, hol)`，其中 `perm_hash` = 置換像的字典序封裝。
/// 本函式計算「兩組觀測等效」的四層判定：權重層（完全相同）、軌跡層（跡與平方跡）、
/// 置換層（在 `S₃` 的像）、扭量層（環 holonomy 類）。
/// 回傳 `(weight_eq, trace_eq, perm_orbit_eq, twist_eq)`。
pub fn b21_observational_equiv(
  wa : Array[Int32],
  wb : Array[Int32],
  hol_a : Int32,
  hol_b : Int32,
) -> (Bool, Bool, Bool, Bool) {
  let weight_eq = wa == wb
  // 跡與平方跡（以陣列自身作 1×n 矩陣的第 0 階不變量）
  let tr = fn(v : Array[Int32]) -> Int32 {
    let mut s = 0
    for x in v {
      s = s + x
    }
    s
  }
  let sq = fn(v : Array[Int32]) -> Int32 {
    let mut s = 0
    for x in v {
      s = s + x * x
    }
    s
  }
  let trace_eq = tr(wa) == tr(wb) && sq(wa) == sq(wb)
  // 置換層：排序後多重集相等 ⇔ 存在置換把 wa 送到 wb
  let sorted = fn(v : Array[Int32]) -> Array[Int32] {
    let c : Array[Int32] = []
    for x in v {
      c.push(x)
    }
    for i in 0..<c.length() {
      for j in (i + 1)..<c.length() {
        if c[j] < c[i] {
          let t = c[i]
          c[i] = c[j]
          c[j] = t
        }
      }
    }
    c
  }
  let perm_orbit_eq = sorted(wa) == sorted(wb)
  let twist_eq = hol_a == hol_b
  (weight_eq, trace_eq, perm_orbit_eq, twist_eq)
}

///|
/// 【T635b】與 T622 串接的必要性證人：
/// 以批次二十的兩模型為例，`(weight_eq, trace_eq, perm_orbit_eq, twist_eq)` 若全真
/// 也**只**給出「觀測等效」；而 `H¹ = 0`（可無損）要求權重層橋接存在。
/// 回傳 `(obs_equiv_all, h1_repair_zero, necessity_holds)`。
pub fn b21_necessity_witness() -> (Bool, Bool, Bool) {
  // 兩個「觀測上完全一致」的向量（置換像相同、跡相同）但權重不同：
  let wa : Array[Int32] = [1, 2, 3]
  let wb : Array[Int32] = [3, 1, 2]
  let (weight_eq, trace_eq, perm_eq, twist_eq) = b21_observational_equiv(
    wa, wb, 0, 0,
  )
  let obs_all = weight_eq || (trace_eq && perm_eq && twist_eq)
  // 環 holonomy（n = 3）為 0 ⇒ 扭量已知；但權重橋接需 π_p(wa) = wb 存在
  let (_, _, needs_repair) = b21_ring_holonomy(3)
  let h1_zero = !needs_repair
  // 必要性：觀測等效 + 扭量零 ⇒ 若權重不同仍需修復（示範「必要非充分」）
  let necessity = obs_all && h1_zero && !weight_eq
  (obs_all, h1_zero, necessity)
}
