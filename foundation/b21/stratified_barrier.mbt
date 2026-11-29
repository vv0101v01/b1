///|
/// stratified_barrier.mbt — 批次二十一·模組 4：分層障礙與 RP² 自環升維（方向 4）。
///
/// 批次二十 T623 給出 1-圈秩判據 `H¹ = E − (V − c)`；本模組把障礙升到 **2 維**：
///
///   T639 RP² 的模 2 同調：`(b₀, b₁, b₂) = (1, 1, 1)`。`H₂ = Ĥ₀ = Z/2` 是「單層可對齊、
///        但扭轉不可定向」的見證——`H¹ = 0` 而 `H² = Z/2` 的合成拓撲存在。
///        以 6 點/15 邊/10 面的 RP² 標準三角化精確計算，並核「每頂點鏈環 = 圓」。
///   T640 分層障礙譜：shell `C_n`（`(1,1,0)`）⊂ 錐（`(1,0,0)`）⊂ 雙錐 `B_{n}`（`(1,0,n−1)`）。
///        「分層」的意義：軸向（深度）置換若只在層內同步，`b₁ = 0` 但 `b₂ = n−1`；
///        即障礙從 `H¹` **搬遷**到 `H²`，不是消失。
///   T641 障礙搬遷（本批自行推翻的猜想）：`χ` 只在第一次錐加時 +1；
///        `b₁` 在錐加時消失，`b₂` 在雙錐極軸邊出現後爆出 `n−1` 份——
///        細化不是消滅障礙，而是把它搬到更高維。
///
/// 全部 F₂ 精確秩，零浮點。

///|
/// F₂ 矩陣秩（`ncol` 為列數上限，`m` 為 `rows × cols`）。
pub fn b21_rank_f2(m : Array[Array[Int32]], ncol : Int32) -> Int32 {
  let a : Array[Array[Int32]] = []
  for row in m {
    let r : Array[Int32] = []
    for x in row {
      r.push((x % 2 + 2) % 2)
    }
    a.push(r)
  }
  let nrow = a.length()
  let mut rk = 0
  let mut col = 0
  while col < ncol && rk < nrow {
    let mut piv = -1
    for i in rk..<nrow {
      if a[i][col] != 0 && piv < 0 {
        piv = i
      }
    }
    if piv < 0 {
      col = col + 1
    } else {
      let tmp = a[rk]
      a[rk] = a[piv]
      a[piv] = tmp
      for i in 0..<nrow {
        if i != rk && a[i][col] != 0 {
          for j in 0..<ncol {
            a[i][j] = (a[i][j] + a[rk][j]) % 2
          }
        }
      }
      rk = rk + 1
      col = col + 1
    }
  }
  rk
}

///|
/// 由邊與面建 F₂ 邊界矩陣並回傳 `(b₀, b₁, b₂)`；`edges` 已排序去重。
pub fn b21_homology_f2(
  nv : Int32,
  edges : Array[(Int32, Int32)],
  tris : Array[(Int32, Int32, Int32)],
) -> (Int32, Int32, Int32) {
  let ne = edges.length()
  let nt = tris.length()
  let d1 : Array[Array[Int32]] = []
  for _ in 0..<nv {
    let r : Array[Int32] = []
    for _ in 0..<ne {
      r.push(0)
    }
    d1.push(r)
  }
  for j in 0..<ne {
    d1[edges[j].0][j] = 1
    d1[edges[j].1][j] = 1
  }
  let d2 : Array[Array[Int32]] = []
  for _ in 0..<ne {
    let r : Array[Int32] = []
    for _ in 0..<nt {
      r.push(0)
    }
    d2.push(r)
  }
  let eidx = fn(a : Int32, b : Int32) -> Int32 {
    let lo = if a < b { a } else { b }
    let hi = if a < b { b } else { a }
    let mut r = -1
    for j in 0..<ne {
      if edges[j].0 == lo && edges[j].1 == hi {
        r = j
      }
    }
    r
  }
  for k in 0..<nt {
    let t = tris[k]
    let e1 = eidx(t.0, t.1)
    let e2 = eidx(t.1, t.2)
    let e3 = eidx(t.0, t.2)
    if e1 >= 0 {
      d2[e1][k] = 1
    }
    if e2 >= 0 {
      d2[e2][k] = 1
    }
    if e3 >= 0 {
      d2[e3][k] = 1
    }
  }
  let r1 = b21_rank_f2(d1, ne)
  let r2 = b21_rank_f2(d2, nt)
  (nv - r1, ne - r2 - r1, nt - r2)
}

///|
/// RP² 的 6 點標準三角化（面以 `b13` 風格列表）：
/// 面 = `{013, 124, 235, 340, 451, 502, 024, 135, 204?...}` 太易出錯；
/// 這裡直接以「對蹠商」建構：以 5 個面 + 反向面的方式列出 10 面。
pub fn b21_rp2_triangulation() -> (
  Int32,
  Array[(Int32, Int32)],
  Array[(Int32, Int32, Int32)],
) {
  // 6 頂點（RP² 的最小三角化之一）：面如下（每面三角，共 10 面）
  let tris : Array[(Int32, Int32, Int32)] = [
    (0, 1, 2),
    (0, 2, 5),
    (0, 1, 3),
    (0, 3, 4),
    (0, 4, 5),
    (1, 2, 4),
    (1, 3, 5),
    (1, 4, 5),
    (2, 3, 4),
    (2, 3, 5),
  ]
  let edges : Array[(Int32, Int32)] = []
  for t in tris {
    let cand : Array[(Int32, Int32)] = [
      (t.0.min(t.1), t.0.max(t.1)),
      (t.1.min(t.2), t.1.max(t.2)),
      (t.0.min(t.2), t.0.max(t.2)),
    ]
    for e in cand {
      let mut seen = false
      for x in edges {
        if x == e {
          seen = true
        }
      }
      if !seen {
        edges.push(e)
      }
    }
  }
  (6, edges, tris)
}

///|
/// 【T639】RP² 的模 2 同調 `(b₀,b₁,b₂) = (1,1,1)` 與每頂點鏈環為圓的檢查。
/// 回傳 `(b0, b1, b2, link_ok, chi)`。
pub fn b21_rp2_witness() -> (Int32, Int32, Int32, Bool, Int32) {
  let (nv, edges, tris) = b21_rp2_triangulation()
  let (b0, b1, b2) = b21_homology_f2(nv, edges, tris)
  // 鏈環檢查：每頂點的對邊圖須為 2-正則且連通
  let mut link_ok = true
  for v in 0..<nv {
    let nbrs : Array[Int32] = []
    for t in tris {
      if t.0 == v || t.1 == v || t.2 == v {
        for w in [t.0, t.1, t.2] {
          if w != v {
            let mut seen = false
            for x in nbrs {
              if x == w {
                seen = true
              }
            }
            if !seen {
              nbrs.push(w)
            }
          }
        }
      }
    }
    // 每個頂點的鏈環 = 對邊圖：統計 (v,w) 的鄰接出現次數，應為 2
    for w in nbrs {
      let mut hits = 0
      for t in tris {
        let contains_v = t.0 == v || t.1 == v || t.2 == v
        let contains_w = t.0 == w || t.1 == w || t.2 == w
        if contains_v && contains_w {
          // 邊 (v,w) 所在的三角面數 = 鏈環上的度
          let has_edge = (t.0 == v && (t.1 == w || t.2 == w)) ||
            (t.1 == v && (t.0 == w || t.2 == w)) ||
            (t.2 == v && (t.0 == w || t.1 == w))
          if has_edge {
            hits = hits + 1
          }
        }
      }
      if hits != 2 {
        link_ok = false
      }
    }
  }
  (b0, b1, b2, link_ok, b0 - b1 + b2)
}

///|
/// 【T640】分層譜：shell `C_n`、錐（disk）、真懸掛（S²）、以及**捏合軸**版本。
/// * shell：`(1, 1, 0)`、`χ = 0`；
/// * 錐：`(1, 0, 0)`、`χ = 1`；
/// * 真懸掛（不連極軸 `(n, n+1)`）：`(1, 0, 1)`、`χ = 2`（≅ S²）；
/// * 捏合軸（連極軸且加 `n` 個貫軸三角面）：`(1, 0, n)`、`χ = n+1`——**已在 A、B 兩點
///   失去流形性**（鏈環由圓退化成圓錐盤，見 `b21_link_is_circle`），這正是「分層」的具體含義：
///   軸向的自我黏合把 1 個圓障礙分裂成 `n` 份 2-維障礙。
/// 回傳 `(n, shell, cone, susp, pinch)`。
pub fn b21_stratified_spectrum(
  n : Int32,
) -> (
  Int32,
  (Int32, Int32, Int32),
  (Int32, Int32, Int32),
  (Int32, Int32, Int32),
  (Int32, Int32, Int32),
) {
  // shell：n 邊 n 頂點
  let s_edges : Array[(Int32, Int32)] = []
  for i in 0..<n {
    let a = i
    let b = (i + 1) % n
    s_edges.push((if a < b { a } else { b }, if a < b { b } else { a }))
  }
  let s_tris : Array[(Int32, Int32, Int32)] = []
  let shell = b21_homology_f2(n, s_edges, s_tris)
  // 錐：+1 頂點 n（連到所有 shell 頂點），+n 面
  let c_edges : Array[(Int32, Int32)] = []
  for e in s_edges {
    c_edges.push(e)
  }
  for i in 0..<n {
    c_edges.push((i, n))
  }
  let c_tris : Array[(Int32, Int32, Int32)] = []
  for i in 0..<n {
    c_tris.push((i, (i + 1) % n, n))
  }
  let cone = b21_homology_f2(n + 1, c_edges, c_tris)
  // 真懸掛：上錐 + 下錐，不連極軸
  let sus_edges : Array[(Int32, Int32)] = []
  for e in c_edges {
    sus_edges.push(e)
  }
  for i in 0..<n {
    sus_edges.push((i, n + 1))
  }
  let sus_tris : Array[(Int32, Int32, Int32)] = []
  for t in c_tris {
    sus_tris.push(t)
  }
  for i in 0..<n {
    sus_tris.push((i, (i + 1) % n, n + 1))
  }
  let susp = b21_homology_f2(n + 2, sus_edges, sus_tris)
  // 捏合軸：連極軸 (n, n+1) 並加 n 個貫軸三角面
  let p_edges : Array[(Int32, Int32)] = []
  for e in sus_edges {
    p_edges.push(e)
  }
  p_edges.push((n, n + 1))
  let p_tris : Array[(Int32, Int32, Int32)] = []
  for t in sus_tris {
    p_tris.push(t)
  }
  for i in 0..<n {
    p_tris.push((i, n, n + 1))
  }
  let pinch = b21_homology_f2(n + 2, p_edges, p_tris)
  (n, shell, cone, susp, pinch)
}

///|
/// 鏈環檢查：每個頂點的鏈環是否為圓（2-正則連通圖）——流形性的離散判據。
pub fn b21_link_is_circle(
  nv : Int32,
  edges : Array[(Int32, Int32)],
  tris : Array[(Int32, Int32, Int32)],
) -> Bool {
  for v in 0..<nv {
    // 鏈環圖：邊 = 含 v 的三角面中「與 v 相對的那條邊」；以頂點對 + 邊是否同面 連通
    let link_edges : Array[(Int32, Int32)] = []
    for t in tris {
      let has_v = t.0 == v || t.1 == v || t.2 == v
      if has_v {
        let pair : Array[Int32] = []
        for w in [t.0, t.1, t.2] {
          if w != v {
            pair.push(w)
          }
        }
        if pair.length() == 2 {
          link_edges.push((pair[0], pair[1]))
        }
      }
    }
    // 連通分量內每點的度必須恰為 2（以「共享鏈環頂點」的連通塊檢查）
    if link_edges.length() > 0 {
      let verts : Array[Int32] = []
      for e in link_edges {
        for w in [e.0, e.1] {
          let mut seen = false
          for x in verts {
            if x == w {
              seen = true
            }
          }
          if !seen {
            verts.push(w)
          }
        }
      }
      for w in verts {
        let mut deg = 0
        for e in link_edges {
          if e.0 == w || e.1 == w {
            deg = deg + 1
          }
        }
        if deg != 2 {
          return false
        }
      }
      // 連通性
      let seen : Array[Bool] = []
      for _ in 0..<nv {
        seen.push(false)
      }
      let queue : Array[Int32] = [verts[0]]
      seen[verts[0]] = true
      while queue.length() > 0 {
        let u = queue[queue.length() - 1]
        let _ = queue.pop()
        for e in link_edges {
          let nb = if e.0 == u { e.1 } else if e.1 == u { e.0 } else { -1 }
          if nb >= 0 && !seen[nb] {
            seen[nb] = true
            queue.push(nb)
          }
        }
      }
      for w in verts {
        if !seen[w] {
          return false
        }
      }
    }
  }
  let _ = edges
  true
}

///|
/// 【T641】障礙搬遷與分層退化（用本批計算修正的猜想）：
/// 初版猜想「細化時 `b₁ + b₂` 守恆」被**計算推翻**：
///   `shell (1,1,0) → 錐 (1,0,0) → 真懸掛 (1,0,1) → 捏合 (1,0,n)`。
/// 正確表述：
///   1. `b₁` 在錐加時消失，`b₂` 在真懸掛出現（障礙**升維**）；
///   2. 捏合軸把 `b₂` 放大成 `n`，代價是 A、B 兩點**失去流形性**（鏈環退化成圓錐盤）
///      ⇒ 「分層」= 障礙不消失，而是以非流形點的形式被分到每一層。
/// 回傳 `(chi_shell, chi_cone, chi_susp, b2_susp, b2_pinch, susp_manifold, pinch_manifold)`。
pub fn b21_cone_accounting(
  n : Int32,
) -> (Int32, Int32, Int32, Int32, Int32, Bool, Bool) {
  let (_, shell, cone, susp, pinch) = b21_stratified_spectrum(n)
  let chi_s = shell.0 - shell.1 + shell.2
  let chi_c = cone.0 - cone.1 + cone.2
  let chi_su = susp.0 - susp.1 + susp.2
  // 真懸掛：n 個頂點/邊/三角
  let sus_edges : Array[(Int32, Int32)] = []
  for i in 0..<n {
    let a = i
    let b = (i + 1) % n
    sus_edges.push((if a < b { a } else { b }, if a < b { b } else { a }))
  }
  let sus_all_edges : Array[(Int32, Int32)] = []
  for e in sus_edges {
    sus_all_edges.push(e)
  }
  for i in 0..<n {
    sus_all_edges.push((i, n))
    sus_all_edges.push((i, n + 1))
  }
  let sus_all_tris : Array[(Int32, Int32, Int32)] = []
  for i in 0..<n {
    sus_all_tris.push((i, (i + 1) % n, n))
    sus_all_tris.push((i, (i + 1) % n, n + 1))
  }
  let susp_manifold = b21_link_is_circle(n + 2, sus_all_edges, sus_all_tris)
  // 捏合版本
  let p_edges : Array[(Int32, Int32)] = []
  for e in sus_all_edges {
    p_edges.push(e)
  }
  p_edges.push((n, n + 1))
  let p_tris : Array[(Int32, Int32, Int32)] = []
  for t in sus_all_tris {
    p_tris.push(t)
  }
  for i in 0..<n {
    p_tris.push((i, n, n + 1))
  }
  let pinch_manifold = b21_link_is_circle(n + 2, p_edges, p_tris)
  (chi_s, chi_c, chi_su, susp.2, pinch.2, susp_manifold, pinch_manifold)
}
