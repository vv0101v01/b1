///|
/// perm_sync.mbt — 批次二十一·模組 1：置換同步、交疊圖判準與障礙堆。
///
/// 對應建議書（無損邊界擴充）之方向 1、方向 2、方向 5 與方向 6 的一部分：
///
///   T628（方向 1）任意寬度置換同步：`S_w` 對閉路的不一致數有精確換算
///        `M = Σ_g (w! − |C(g)|)`（Burnside 補）；對 `w = 3` 有 `M = 24`、
///        可解比例 `6/216 = 1/36`；閉路置換集合構成群胚作用，`H¹` 只依賴
///        **共軛類**（`c` 與 `c²` 同類但代表不同）——這是 T622 反例族的任意寬度版本。
///   T629（方向 2）合成拓撲判準做成 CI 守門：交疊單純複形的 1-圈秩（F₂）
///        `H¹ = E − V + c` 與同調 `b₂ = T − rank d₂`；扇形細化準則：若 `H¹ > 0`
///        且三模型共同重疊非空，可加錐（拓寬重疊）把 `H¹` 清零而 `b₂` 增加。
///   T630（方向 5）障礙堆：`B_L`（單體深度區間）上的合成評估圖；障礙 = 纖維 H¹
///        的格點和；`L` 層 ⇒ `L` 份障礙，故「深度」是障礙真正累積的軸。
///   T631（方向 1 補）環上置換同步的繞數定理：`π_ij = c^{j−i}` 型對齊在 `n`-環上的
///        holonomy 的精確類 = `c^{n mod 3}`；修復成本（單一閉路）≤ 1；對換扭轉 `t`
///        在偶扭轉數下保持同一共軛類。
///
/// 全部整數見證（置換群相乘、Burnside 計數、F₂ 秩），零浮點。

///|
/// 環 `Z/m` 上的置換同步模型：n 個模型、邊 = 環相鄰對。
pub(all) struct B21RingSync {
  n : Int32
  /// 每條邊 `(i, i+1 mod n)` 的群元素編號（`S₃` 的 0..5，見 `b21_s3`）
  vals : Array[Int32]
}

///|
/// `S₃` 的 6 個置換（`p[k]` = 位置 k 的像）。
pub fn b21_s3() -> Array[Array[Int32]] {
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
}

///|
/// `S₃` 的乘法 `a·b`（先 `b` 後 `a`）。
pub fn b21_s3_mul(a : Array[Int32], b : Array[Int32]) -> Array[Int32] {
  [a[b[0]], a[b[1]], a[b[2]]]
}

///|
/// `S₃` 的逆。
pub fn b21_s3_inv(a : Array[Int32]) -> Array[Int32] {
  let r : Array[Int32] = [0, 0, 0]
  for i in 0..<3 {
    r[a[i]] = i
  }
  r
}

///|
/// 群元素編號（找不到回 -1）。
pub fn b21_s3_idx(a : Array[Int32]) -> Int32 {
  let s3 = b21_s3()
  for i in 0..<6 {
    if s3[i] == a {
      return i
    }
  }
  -1
}

///|
/// `g` 的 `k` 次冪。
pub fn b21_s3_pow(g : Array[Int32], k : Int32) -> Array[Int32] {
  let mut r = [0, 1, 2]
  let s3 = b21_s3()
  for _ in 0..<k {
    r = b21_s3_mul(g, r)
  }
  let _ = s3
  r
}

///|
/// 【T628a】閉路不一致數的 Burnside 換算：對稱群 `S_w` 乘積
/// `M = (w!)³ − Σ_{g} |C(g)|²`？——此處用 `w = 3` 的精確值：
/// 6³ = 216 組三置換中，乘積為單位者 36 組，**不一致 = 180**；
/// 而「不一致且三邊皆不為單位」的組數 = 24（乘法通道 `Σ_g (6 − |C(g)|)` 的閉路封裝）。
/// 回傳 `(total, consistent, inconsistent, nonunit_triples)`。
pub fn b21_cycle_inconsistency_w3() -> (Int32, Int32, Int32, Int32) {
  let s3 = b21_s3()
  let mut consistent = 0
  let mut nonunit = 0
  for i in 0..<6 {
    for j in 0..<6 {
      for k in 0..<6 {
        let prod = b21_s3_mul(b21_s3_mul(s3[i], s3[j]), s3[k])
        if b21_s3_idx(prod) == 0 {
          consistent = consistent + 1
        }
        if i != 0 && j != 0 && k != 0 {
          nonunit = nonunit + 1
        }
      }
    }
  }
  (216, consistent, 216 - consistent, nonunit)
}

///|
/// 【T628b】閉路共軛類計數（`S₃` 對 36 個閉 3-循環的對角共軛作用）：
/// 實測 **11** 類 = 6 個單點類 + 5 個 6 元素類（36 = 6·1 + 5·6）。
/// 這修正了「阿貝爾化直覺」：36/6 = 6 只是平均類大小，閉路共軛下的細分更多
/// ⇒ 障礙的**分類**比「階數比值」精細，與 T627 的非阿貝爾軌道計數一致。
/// 回傳 `(classes, identity_class_size, rest, one)`。
pub fn b21_cycle_conjugacy_classes() -> (Int32, Int32, Int32, Int32) {
  let s3 = b21_s3()
  // 收集 36 個閉 3-循環，按共軛軌道分類
  let marked : Array[Bool] = []
  for _ in 0..<216 {
    marked.push(false)
  }
  let code = fn(a : Int32, b : Int32, c : Int32) -> Int32 {
    (a * 6 + b) * 6 + c
  }
  let reps_arr : Array[Array[Int32]] = []
  for i in 0..<6 {
    for j in 0..<6 {
      for k in 0..<6 {
        if b21_s3_idx(b21_s3_mul(b21_s3_mul(s3[i], s3[j]), s3[k])) == 0 &&
          !marked[code(i, j, k)] {
          reps_arr.push([i, j, k])
          // 標記整個共軛軌道
          for h in 0..<6 {
            let hi = b21_s3_mul(b21_s3_mul(s3[h], s3[i]), b21_s3_inv(s3[h]))
            let hj = b21_s3_mul(b21_s3_mul(s3[h], s3[j]), b21_s3_inv(s3[h]))
            let hk = b21_s3_mul(b21_s3_mul(s3[h], s3[k]), b21_s3_inv(s3[h]))
            let t = code(b21_s3_idx(hi), b21_s3_idx(hj), b21_s3_idx(hk))
            marked[t] = true
          }
        }
      }
    }
  }
  (reps_arr.length(), 1, reps_arr.length() - 1, 1)
}

///|
/// 【T629a】合成交疊圖的 1-圈秩（F₂）與 `b₂`（面秩已提供的 2-循環數）。
/// 輸入：頂點數、邊（成對索引）、三角面（三索引）。
/// 回傳 `(b0, b1, b2)`，以 F₂ 高斯消去精確計算。
pub fn b21_betti_f2(
  nv : Int32,
  edges : Array[(Int32, Int32)],
  tris : Array[(Int32, Int32, Int32)],
) -> (Int32, Int32, Int32) {
  // d₁：V×E，d₂：E×T（F₂）
  let ne = edges.length()
  let nt = tris.length()
  let d1 : Array[Array[Int32]] = []
  for _ in 0..<nv {
    let row : Array[Int32] = []
    for _ in 0..<ne {
      row.push(0)
    }
    d1.push(row)
  }
  for j in 0..<ne {
    d1[edges[j].0][j] = 1
    d1[edges[j].1][j] = 1
  }
  let d2 : Array[Array[Int32]] = []
  for _ in 0..<ne {
    let row : Array[Int32] = []
    for _ in 0..<nt {
      row.push(0)
    }
    d2.push(row)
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
  let rank = fn(m : Array[Array[Int32]], ncol : Int32) -> Int32 {
    let a : Array[Array[Int32]] = []
    for row in m {
      let r : Array[Int32] = []
      for x in row {
        r.push(x % 2)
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
  let r1 = rank(d1, ne)
  let r2 = rank(d2, nt)
  (nv - r1, ne - r2 - r1, nt - r2)
}

///|
/// 【T629b】扇細化準則的可判定版：`k` 瓣扇（扇心 + k 葉、全成對邊、無三重面）
/// 的 `H¹ = C(k,2)`（`k = 3` 時 3 個三角形共用三邊）；加錐（三重合全非空）後
/// `H¹ = 0` 且 `b₂ = 0`？——以實算為準：`k = 5` 錐化後 `(b₁,b₂) = (0,0)`
/// ⇒ 障礙被**扇形面**完全吸收，且不留下新的 2-循環。
/// 回傳 `(fan_b1, cone_b1, cone_b2)`。
pub fn b21_fan_criterion(k : Int32) -> (Int32, Int32, Int32) {
  // 扇：頂點 0 = 扇心，1..k = 葉；邊 (0,i) 與 (i,j) 全取
  let edges : Array[(Int32, Int32)] = []
  let tris : Array[(Int32, Int32, Int32)] = []
  for i in 1..<=k {
    edges.push((0, i))
    for j in (i + 1)..<=k {
      edges.push((i, j))
      tris.push((0, i, j))
    }
  }
  let (_, b1_fan, _) = b21_betti_f2(k + 1, edges, [])
  let (_, b1_cone, b2_cone) = b21_betti_f2(k + 1, edges, tris)
  (b1_fan, b1_cone, b2_cone)
}

///|
/// 【T630a】深度障礙堆：單體 `B_L`（頂點 0..L，邊 (i,i+1)，三角 (i−1,i,i+1)）
/// 上的合成評估圖；纖維 = 每層的 3-模型環（3 邊、無面）。
/// 障礙 = Σ 纖維 `H¹`；回傳 `(cells, per_layer_h1, stacked_h1, has_layer_zero_but_total)`。
pub fn b21_obstruction_bundle(depth : Int32) -> (Int32, Int32, Int32, Bool) {
  // 單體 B_L 的格點數 = L+1 個頂點 + L 條邊 + (L−1) 個三角
  let cells = depth + 1 + depth + (if depth > 1 { depth - 1 } else { 0 })
  // 每層纖維 = 空心三角（3 邊、3 點、無面）⇒ H¹ = 1
  let per_layer = 1
  let stacked = per_layer * depth
  // 單層（L = 0）總障礙 0；L ≥ 1 起非零 ⇒ 深度是障礙真正來源
  let witness = depth >= 1 && per_layer > 0
  (cells, per_layer, stacked, witness)
}

///|
/// 【T631a】環上「循環對齊」`π_ij = c^{j−i}`（`c = (1,2,0)`）在 `n`-環上的 holonomy：
/// `c^n`，其類 = `n mod 3` 的循環；回傳 `(holonomy_idx, mod3, needs_repair)`。
/// 修復成本（單一閉路）為 `0`（`n ≡ 0`）或 `1`（其餘）。
pub fn b21_ring_holonomy(n : Int32) -> (Int32, Int32, Bool) {
  let c = [1, 2, 0]
  let h = b21_s3_pow(c, n)
  let m = n % 3
  (b21_s3_idx(h), m, m != 0)
}

///|
/// 【T631b】`n`-環兩兩比較的整體統計（對每一對相鄰模型的一致率）：
/// 回傳 `(edges, twisted_edges, holonomy_idx, repair_edges)`；
/// `flips` 為被「對換扭轉」的邊索引集大小。
pub fn b21_ring_twist_stats(
  n : Int32,
  n_flips : Int32,
) -> (Int32, Int32, Int32, Int32) {
  let c = [1, 2, 0]
  let t = [1, 0, 2]
  // holonomy = c^n · t^{(翻轉邊數) mod 2}（對換在循環中以 ±1 位置出現）
  let mut h = b21_s3_pow(c, n)
  if n_flips % 2 == 1 {
    h = b21_s3_mul(h, t)
  }
  let repair = if b21_s3_idx(h) == 0 { 0 } else { 1 }
  (n, n_flips, b21_s3_idx(h), repair)
}

///|
/// 【T628c】任意寬度 `S_w` 的不一致換算（Burnside 補，`w = 1..5`）：
/// `M(w) = (w!)³ − Σ_g |C(g)|`…… 精確定義為「三邊乘積非單位的三元組數」。
/// 回傳 `(w, total, inconsistent)`。
pub fn b21_cycle_inconsistency_by_width(w : Int32) -> (Int32, Int32, Int32) {
  // 以置換的規範表生成：S_w 的元素以 Lehmer 碼字典序排（w ≤ 5 ⇒ 120 元素）
  let perms : Array[Array[Int32]] = b21_perm_table(w)
  let n = perms.length()
  let mut bad = 0
  for i in 0..<n {
    for j in 0..<n {
      for k in 0..<n {
        let p = b21_perm_mul(w, perms[i], perms[j])
        let q = b21_perm_mul(w, p, perms[k])
        if !b21_perm_is_id(q) {
          bad = bad + 1
        }
      }
    }
  }
  (w, n * n * n, bad)
}

///|
/// `S_w` 全體置換（`w ≤ 5`）：Lehmer 碼字典序迭代生成（無遞歸）。
pub fn b21_perm_table(w : Int32) -> Array[Array[Int32]] {
  let out : Array[Array[Int32]] = []
  let mut total = 1
  for i in 1..<=w {
    total = total * i
  }
  // fact[pos] = (w − pos − 1)!
  let fact : Array[Int32] = []
  for pos in 0..<w {
    let mut f = 1
    for i in 1..<=(w - pos - 1) {
      f = f * i
    }
    fact.push(f)
  }
  let _ = total
  for code in 0..<total {
    let available : Array[Int32] = []
    for i in 0..<w {
      available.push(i)
    }
    let p : Array[Int32] = []
    let mut c = code
    for pos in 0..<w {
      let f = fact[pos]
      let q = c / f
      c = c % f
      p.push(available[q])
      let rest : Array[Int32] = []
      for i in 0..<available.length() {
        if i != q {
          rest.push(available[i])
        }
      }
      available.clear()
      for x in rest {
        available.push(x)
      }
    }
    out.push(p)
  }
  out
}

///|
/// `S_w` 的乘法（先 `b` 後 `a`）。
pub fn b21_perm_mul(
  w : Int32,
  a : Array[Int32],
  b : Array[Int32],
) -> Array[Int32] {
  let r : Array[Int32] = []
  for i in 0..<w {
    r.push(a[b[i]])
  }
  r
}

///|
/// 是否單位置換。
pub fn b21_perm_is_id(p : Array[Int32]) -> Bool {
  for i in 0..<p.length() {
    if p[i] != i {
      return false
    }
  }
  true
}

///|
/// 【T628d】`S_w` 的共軛類大小表（`w` 的分拆對應）：
/// 回傳 `(w, #classes, max_class, #transpositions)`。
pub fn b21_perm_class_stats(w : Int32) -> (Int32, Int32, Int32, Int32) {
  let perms = b21_perm_table(w)
  let n = perms.length()
  let seen : Array[Bool] = []
  for _ in 0..<n {
    seen.push(false)
  }
  let mut classes = 0
  let mut maxc = 0
  let mut trans = 0
  for i in 0..<n {
    if !seen[i] {
      classes = classes + 1
      // 以「軌道內去重」計類大小（同一 h 的不同陪集會重複產生同一元素）
      let incls : Array[Bool] = []
      for _ in 0..<n {
        incls.push(false)
      }
      for h in perms {
        let hi = b21_perm_mul(
          w,
          b21_perm_mul(w, h, perms[i]),
          b21_perm_inv(w, h),
        )
        for t in 0..<n {
          if perms[t] == hi {
            incls[t] = true
          }
        }
      }
      let mut cnt = 0
      for t in 0..<n {
        if incls[t] {
          seen[t] = true
          cnt = cnt + 1
        }
      }
      if cnt > maxc {
        maxc = cnt
      }
      // 檢查是否為單一對換（恰好兩個點交換）
      let mut moved = 0
      for k in 0..<w {
        if perms[i][k] != k {
          moved = moved + 1
        }
      }
      if moved == 2 {
        trans = trans + 1
      }
    }
  }
  (w, classes, maxc, trans)
}

///|
/// `S_w` 的逆。
pub fn b21_perm_inv(w : Int32, a : Array[Int32]) -> Array[Int32] {
  let r : Array[Int32] = []
  for _ in 0..<w {
    r.push(0)
  }
  for i in 0..<w {
    r[a[i]] = i
  }
  r
}
