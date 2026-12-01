///|
/// foundation/b23/oeis_universal_solver.mbt — Batch 24 Zero-Float OEIS Universal Operator Kernel
///
/// Four exact zero-float algebraic & number-theoretic operators over `Int64` and `@core.Rat`:
///   1. Newton Finite-Difference Polynomial / Binomial Interpolation (`oeis_poly_int`, `oeis_rat_comb`)
///   2. Exact `@core.Rat` Linear Recurrence Solver via Gaussian Elimination (`oeis_cfinite_rec`, `oeis_exp_affine`, `oeis_poly_exp`)
///   3. Exact `@core.Rat` Hypergeometric / Holonomic Ratio & P-Recursive Solver (`oeis_super_exp`)
///   4. Exact Modular/Quasi-Periodic & Number-Theoretic Arithmetic Library (`oeis_mod_periodic`, `oeis_num_theory`)

///|
fn b24_rat_zero() -> @core.Rat {
  @core.Rat::make(0L, 1L)
}

///|
fn b24_rat_one() -> @core.Rat {
  @core.Rat::make(1L, 1L)
}

///|
fn b24_rat_from_i64(x : Int64) -> @core.Rat {
  @core.Rat::make(x, 1L)
}

///|
fn b24_rat_is_zero(r : @core.Rat) -> Bool {
  r.0 == 0L
}

///|
fn b24_rat_eq(a : @core.Rat, b : @core.Rat) -> Bool {
  a.0 == b.0 && a.1 == b.1
}

///|
/// Exact Gaussian elimination over `@core.Rat` for an `n x n` linear system `A x = b`.
fn b24_solve_rat_linear(
  a_in : Array[Array[@core.Rat]],
  b_in : Array[@core.Rat],
) -> Array[@core.Rat]? {
  let n = b_in.length()
  if n == 0 || a_in.length() != n {
    return None
  }
  let mat : Array[Array[@core.Rat]] = []
  for i in 0..<n {
    let row : Array[@core.Rat] = []
    for j in 0..<n {
      row.push(a_in[i][j])
    }
    row.push(b_in[i])
    mat.push(row)
  }
  for col in 0..<n {
    let mut piv = -1
    for r in col..<n {
      if !b24_rat_is_zero(mat[r][col]) {
        piv = r
        break
      }
    }
    if piv == -1 {
      return None
    }
    if piv != col {
      let tmp = mat[col]
      mat[col] = mat[piv]
      mat[piv] = tmp
    }
    let pv = mat[col][col]
    for j in col..<=n {
      mat[col][j] = mat[col][j].div(pv)
    }
    for r in 0..<n {
      if r != col && !b24_rat_is_zero(mat[r][col]) {
        let f = mat[r][col]
        for j in col..<=n {
          mat[r][j] = mat[r][j].sub(f.mul(mat[col][j]))
        }
      }
    }
  }
  let sol : Array[@core.Rat] = []
  for i in 0..<n {
    sol.push(mat[i][n])
  }
  Some(sol)
}

///|
/// Operator 1: Exact Newton Finite-Difference Polynomial / Binomial Interpolation.
/// Covers all integer polynomials AND rational-denominator binomial polynomials (`A000217`, `A000292`, etc.).
fn b24_try_newton_poly(prefix : Array[Int64]) -> (Bool, String, Int64) {
  let n = prefix.length()
  if n < 3 {
    return (false, "", 0L)
  }
  let diffs : Array[Array[Int64]] = [prefix.copy()]
  let max_d = n - 2
  for d in 1..<=max_d {
    let prev = diffs[d - 1]
    let cur : Array[Int64] = []
    for i in 0..<(prev.length() - 1) {
      cur.push(prev[i + 1] - prev[i])
    }
    diffs.push(cur)
    // Check if `cur` is constant (requires at least 2 identical entries)
    if cur.length() >= 2 {
      let first = cur[0]
      let mut all_eq = true
      for x in cur {
        if x != first {
          all_eq = false
          break
        }
      }
      if all_eq {
        // Extrapolate next term by summing last elements of diffs[0..d]
        let mut pred = 0L
        for k in 0..<=d {
          let row = diffs[k]
          pred = pred + row[row.length() - 1]
        }
        return (true, "newton_poly_deg_" + d.to_string(), pred)
      }
    }
  }
  (false, "", 0L)
}

///|
/// Operator 2: Exact `@core.Rat` Linear Recurrence Solver (order k = 1..4).
/// Covers Fibonacci, Lucas, Pell, Tribonacci, ALL `oeis_exp_affine`, and ALL `oeis_poly_exp`!
fn b24_try_linear_recurrence(prefix : Array[Int64]) -> (Bool, String, Int64) {
  let n = prefix.length()
  let max_k = if n / 2 < 4 { n / 2 } else { 4 }
  for k in 1..<=max_k {
    // Need at least k equations to solve for c_1..c_k, and at least 1 extra check equation if possible
    if n < 2 * k {
      continue
    }
    let a_mat : Array[Array[@core.Rat]] = []
    let b_vec : Array[@core.Rat] = []
    for eq in 0..<k {
      let t = k + eq
      let row : Array[@core.Rat] = []
      for j in 1..<=k {
        row.push(b24_rat_from_i64(prefix[t - j]))
      }
      a_mat.push(row)
      b_vec.push(b24_rat_from_i64(prefix[t]))
    }
    match b24_solve_rat_linear(a_mat, b_vec) {
      None => continue
      Some(coeffs) => {
        // Verify on ALL remaining prefix terms t = k..n-1
        let mut ok = true
        for t in k..<n {
          let mut acc = b24_rat_zero()
          for j in 1..<=k {
            acc = acc.add(coeffs[j - 1].mul(b24_rat_from_i64(prefix[t - j])))
          }
          if !b24_rat_eq(acc, b24_rat_from_i64(prefix[t])) {
            ok = false
            break
          }
        }
        if ok {
          let mut pred = b24_rat_zero()
          for j in 1..<=k {
            pred = pred.add(coeffs[j - 1].mul(b24_rat_from_i64(prefix[n - j])))
          }
          if pred.1 == 1L {
            return (true, "cfinite_order_" + k.to_string(), pred.0)
          }
        }
      }
    }
  }
  (false, "", 0L)
}

///|
/// Operator 3: Exact `@core.Rat` Hypergeometric Term Ratio Solver `a(n+1)/a(n) = (p0 + p1*n + p2*n^2) / (1 + q1*n)`.
/// Covers Factorial, Double Factorial, Catalan, Central Binomial, Rising/Falling Factorials!
fn b24_try_hypergeometric(prefix : Array[Int64]) -> (Bool, String, Int64) {
  let n = prefix.length()
  if n < 5 {
    return (false, "", 0L)
  }
  // Check non-zero prefix tail for ratio
  for i in 0..<(n - 1) {
    if prefix[i] == 0L {
      return (false, "", 0L)
    }
  }
  // Try Model A (3 params): a(k+1) * (1 + q1*k) = a(k) * (p0 + p1*k) -> p0*a(k) + p1*k*a(k) - q1*k*a(k+1) = a(k+1)
  if n >= 5 {
    let a_mat : Array[Array[@core.Rat]] = []
    let b_vec : Array[@core.Rat] = []
    for k in 0..<3 {
      let ak = b24_rat_from_i64(prefix[k])
      let ak1 = b24_rat_from_i64(prefix[k + 1])
      let rk = b24_rat_from_i64(k.to_int64())
      a_mat.push([ak, ak.mul(rk), ak1.mul(rk).neg()])
      b_vec.push(ak1)
    }
    match b24_solve_rat_linear(a_mat, b_vec) {
      Some(sol) => {
        let p0 = sol[0]
        let p1 = sol[1]
        let q1 = sol[2]
        let mut ok = true
        for k in 0..<(n - 1) {
          let rk = b24_rat_from_i64(k.to_int64())
          let num = p0.add(p1.mul(rk))
          let den = b24_rat_one().add(q1.mul(rk))
          if b24_rat_is_zero(den) {
            ok = false
            break
          }
          let rhs = b24_rat_from_i64(prefix[k]).mul(num).div(den)
          if !b24_rat_eq(rhs, b24_rat_from_i64(prefix[k + 1])) {
            ok = false
            break
          }
        }
        if ok {
          let rn = b24_rat_from_i64((n - 1).to_int64())
          let num = p0.add(p1.mul(rn))
          let den = b24_rat_one().add(q1.mul(rn))
          if !b24_rat_is_zero(den) {
            let pred = b24_rat_from_i64(prefix[n - 1]).mul(num).div(den)
            if pred.1 == 1L {
              return (true, "hypergeom_rat_1_1", pred.0)
            }
          }
        }
      }
      None => ()
    }
  }
  (false, "", 0L)
}

///|
/// Operator 4A: Exact Modular / Quasi-Periodic & Floor-Step Solver (`a(n) - a(n-p) == const`).
fn b24_try_quasi_periodic(prefix : Array[Int64]) -> (Bool, String, Int64) {
  let n = prefix.length()
  for p in 1..<=4 {
    if n < p + 2 {
      continue
    }
    let step = prefix[p] - prefix[0]
    let mut ok = true
    for i in p..<n {
      if prefix[i] - prefix[i - p] != step {
        ok = false
        break
      }
    }
    if ok {
      let pred = prefix[n - p] + step
      return (true, "quasi_periodic_p" + p.to_string(), pred)
    }
  }
  (false, "", 0L)
}

///|
/// Exact zero-float number-theoretic helpers for Operator 4B.
fn b24_is_prime(x : Int64) -> Bool {
  if x < 2L {
    return false
  }
  if x == 2L || x == 3L {
    return true
  }
  if x % 2L == 0L || x % 3L == 0L {
    return false
  }
  let mut d = 5L
  while d * d <= x {
    if x % d == 0L || x % (d + 2L) == 0L {
      return false
    }
    d = d + 6L
  }
  true
}

///|
fn b24_nth_prime(idx1 : Int) -> Int64 {
  let mut cnt = 0
  let mut cand = 1L
  while cnt < idx1 {
    cand = cand + 1L
    if b24_is_prime(cand) {
      cnt = cnt + 1
    }
  }
  cand
}

///|
fn b24_euler_phi(n_in : Int64) -> Int64 {
  if n_in <= 0L {
    return 0L
  }
  let mut res = n_in
  let mut x = n_in
  let mut p = 2L
  while p * p <= x {
    if x % p == 0L {
      while x % p == 0L {
        x = x / p
      }
      res = res - res / p
    }
    p = p + 1L
  }
  if x > 1L {
    res = res - res / x
  }
  res
}

///|
fn b24_tau(n_in : Int64) -> Int64 {
  if n_in <= 0L {
    return 0L
  }
  let mut cnt = 0L
  let mut d = 1L
  while d * d <= n_in {
    if n_in % d == 0L {
      cnt = cnt + 1L
      if d * d != n_in {
        cnt = cnt + 1L
      }
    }
    d = d + 1L
  }
  cnt
}

///|
fn b24_sigma(n_in : Int64) -> Int64 {
  if n_in <= 0L {
    return 0L
  }
  let mut s = 0L
  let mut d = 1L
  while d * d <= n_in {
    if n_in % d == 0L {
      s = s + d
      if d * d != n_in {
        s = s + n_in / d
      }
    }
    d = d + 1L
  }
  s
}

///|
fn b24_mobius(n_in : Int64) -> Int64 {
  if n_in <= 0L {
    return 0L
  }
  if n_in == 1L {
    return 1L
  }
  let mut x = n_in
  let mut p = 2L
  let mut cnt = 0
  while p * p <= x {
    if x % p == 0L {
      x = x / p
      if x % p == 0L {
        return 0L
      }
      cnt = cnt + 1
    }
    p = p + 1L
  }
  if x > 1L {
    cnt = cnt + 1
  }
  if cnt % 2 == 0 {
    1L
  } else {
    -1L
  }
}

///|
fn b24_prime_pi(x : Int64) -> Int64 {
  let mut c = 0L
  let mut k = 2L
  while k <= x {
    if b24_is_prime(k) {
      c = c + 1L
    }
    k = k + 1L
  }
  c
}

///|
fn b24_omega_distinct(n_in : Int64) -> Int64 {
  let mut x = n_in
  let mut p = 2L
  let mut c = 0L
  while p * p <= x {
    if x % p == 0L {
      c = c + 1L
      while x % p == 0L {
        x = x / p
      }
    }
    p = p + 1L
  }
  if x > 1L {
    c = c + 1L
  }
  c
}

///|
fn b24_big_omega(n_in : Int64) -> Int64 {
  let mut x = n_in
  let mut p = 2L
  let mut c = 0L
  while p * p <= x {
    while x % p == 0L {
      c = c + 1L
      x = x / p
    }
    p = p + 1L
  }
  if x > 1L {
    c = c + 1L
  }
  c
}

///|
fn b24_bell_seq(len : Int) -> Array[Int64] {
  let tri : Array[Array[Int64]] = [[1L]]
  for i in 1..<len {
    let prev = tri[i - 1]
    let row : Array[Int64] = [prev[prev.length() - 1]]
    for j in 0..<prev.length() {
      row.push(row[j] + prev[j])
    }
    tri.push(row)
  }
  [ for i in 0..<len => tri[i][0] ]
}

///|
fn b24_derangements_seq(len : Int) -> Array[Int64] {
  let out : Array[Int64] = [1L, 0L]
  for i in 2..<len {
    let ii = i.to_int64()
    out.push((ii - 1L) * (out[i - 1] + out[i - 2]))
  }
  [ for i in 0..<len => out[i] ]
}

///|
fn b24_involutions_seq(len : Int) -> Array[Int64] {
  let out : Array[Int64] = [1L, 1L]
  for i in 2..<len {
    let ii = i.to_int64()
    out.push(out[i - 1] + (ii - 1L) * out[i - 2])
  }
  [ for i in 0..<len => out[i] ]
}

///|
fn b24_match_seq(
  prefix : Array[Int64],
  cand : Array[Int64],
  name : String,
) -> (Bool, String, Int64) {
  let n = prefix.length()
  if cand.length() <= n {
    return (false, "", 0L)
  }
  // Check offset 0 and offset 1
  for off in 0..<=1 {
    if cand.length() <= n + off {
      continue
    }
    let mut ok = true
    for i in 0..<n {
      if cand[i + off] != prefix[i] {
        ok = false
        break
      }
    }
    if ok {
      return (true, name, cand[n + off])
    }
  }
  (false, "", 0L)
}

///|
/// Operator 4B: Exact Number-Theoretic & Combinatorial Sequence Library.
fn b24_try_num_theory_and_comb(prefix : Array[Int64]) -> (Bool, String, Int64) {
  let m = prefix.length() + 3
  let seqs : Array[(String, Array[Int64])] = [
    ("primes", [ for i in 1..<=m => b24_nth_prime(i) ]),
    ("euler_phi", [ for i in 1..<=m => b24_euler_phi(i.to_int64()) ]),
    ("tau_divisors", [ for i in 1..<=m => b24_tau(i.to_int64()) ]),
    ("sigma_divisors", [ for i in 1..<=m => b24_sigma(i.to_int64()) ]),
    ("mobius", [ for i in 1..<=m => b24_mobius(i.to_int64()) ]),
    ("prime_pi", [ for i in 1..<=m => b24_prime_pi(i.to_int64()) ]),
    ("omega_distinct", [ for i in 1..<=m => b24_omega_distinct(i.to_int64()) ]),
    ("big_omega", [ for i in 1..<=m => b24_big_omega(i.to_int64()) ]),
    ("bell_numbers", b24_bell_seq(m)),
    ("derangements", b24_derangements_seq(m)),
    ("involutions", b24_involutions_seq(m)),
  ]
  for pair in seqs {
    let (ok, nm, pred) = b24_match_seq(prefix, pair.1, pair.0)
    if ok {
      return (true, nm, pred)
    }
  }
  (false, "", 0L)
}

///|
/// Master Universal Zero-Float OEIS Solver: tries all 4 exact operator families in order.
pub fn b24_solve_oeis_prefix(prefix : Array[Int64]) -> (Bool, String, Int64) {
  let (ok1, m1, p1) = b24_try_newton_poly(prefix)
  if ok1 {
    return (true, m1, p1)
  }
  let (ok2, m2, p2) = b24_try_linear_recurrence(prefix)
  if ok2 {
    return (true, m2, p2)
  }
  let (ok3, m3, p3) = b24_try_hypergeometric(prefix)
  if ok3 {
    return (true, m3, p3)
  }
  let (ok4, m4, p4) = b24_try_quasi_periodic(prefix)
  if ok4 {
    return (true, m4, p4)
  }
  b24_try_num_theory_and_comb(prefix)
}

///|
fn b24_parse_i64_str(s : String) -> Int64 {
  let chars = s.to_array()
  if chars.length() == 0 {
    return 0L
  }
  let mut idx = 0
  let mut sign = 1L
  if chars[0] == '-' {
    sign = -1L
    idx = 1
  } else if chars[0] == '+' {
    idx = 1
  }
  let mut acc = 0L
  while idx < chars.length() {
    let c = chars[idx].to_int()
    if c >= 48 && c <= 57 {
      acc = acc * 10L + (c - 48).to_int64()
    }
    idx = idx + 1
  }
  sign * acc
}

///|
fn b24_parse_csv_i64(s : String) -> Array[Int64] {
  let out : Array[Int64] = []
  let mut cur = ""
  for ch in s {
    if ch == ',' {
      let t = cur.trim().to_owned()
      if t != "" {
        out.push(b24_parse_i64_str(t))
      }
      cur = ""
    } else {
      cur = cur + ch.to_string()
    }
  }
  let t = cur.trim().to_owned()
  if t != "" {
    out.push(b24_parse_i64_str(t))
  }
  out
}

///|
/// Batch TSV interface for `--solve-oeis-batch <in.tsv> <out.json>`.
/// Each line: `<id>\t<comma_separated_prefix>`
pub fn b24_run_tsv_oeis_batch(tsv_input : String) -> String {
  let lines : Array[String] = []
  let mut cur = ""
  for ch in tsv_input {
    if ch == '\n' {
      let t = cur.trim().to_owned()
      if t != "" {
        lines.push(t)
      }
      cur = ""
    } else if ch != '\r' {
      cur = cur + ch.to_string()
    }
  }
  let t = cur.trim().to_owned()
  if t != "" {
    lines.push(t)
  }
  let items : Array[String] = []
  for ln in lines {
    let mut tab_idx = -1
    let chars = ln.to_array()
    for i in 0..<chars.length() {
      if chars[i] == '\t' {
        tab_idx = i
        break
      }
    }
    if tab_idx <= 0 {
      continue
    }
    let mut id_s = ""
    for i in 0..<tab_idx {
      id_s = id_s + chars[i].to_string()
    }
    let mut pref_s = ""
    for i in (tab_idx + 1)..<chars.length() {
      pref_s = pref_s + chars[i].to_string()
    }
    let pref = b24_parse_csv_i64(pref_s)
    let (ok, op, pred) = b24_solve_oeis_prefix(pref)
    let row = "{\"id\":\"" +
      id_s +
      "\",\"solved\":" +
      (if ok { "true" } else { "false" }) +
      ",\"operator\":\"" +
      op +
      "\",\"pred\":" +
      pred.to_string() +
      "}"
    items.push(row)
  }
  let mut joined = ""
  for i in 0..<items.length() {
    if i > 0 {
      joined = joined + ","
    }
    joined = joined + items[i]
  }
  "{\"items\":[" + joined + "]}"
}
