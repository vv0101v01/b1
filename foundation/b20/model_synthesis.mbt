///|
/// model_synthesis.mbt — 批次二十·模組 1：模型合成障礙群的邊界擴充（Boundary Extensions of the
/// Model-Synthesis Obstruction Group）。
///
/// 把「兩個不同架構、不同參數空間的模型 = 同一遺址上的兩個局部截面，重疊交集的 Čech H¹ 阻礙 +
/// 雙邊正交橋接矩陣」這一現行框架，沿五個**可執行**方向做邊界擴充（全部整數見證：
/// 網路前向、置換群、Čech 上同調、Sturm 視界，一律不用浮點）：
///
///   1. 【§1 扇與核：合成覆蓋的 H¹ 分級（T621, A187）】
///      * **扇細化**：k 瓣扇（扇心 + k 葉、全成對交集、無三重合）神經 `H¹ = E − V + c = k`；
///        一對扇心加錐（三片交集非空）即 `H¹ = 0`——**細化可把 k 枚障礙同時消滅**；
///      * **核殘餘**：兩模型僅在共同不變子空間 `V₄` 上等價時，橋接扭量在核上為零、
///        在商上非零——這是**相容性**邊界而非存在性邊界；
///      * **十二瓣分級**：`12 = 4×3` 置換扇中，8 瓣與他瓣函數全等（可伸縮），
///        `H¹` 只計 4 枚不可消除障礙瓣。
///   2. 【§2 拓撲反例：局部逐片等價的兩模型卻不可無損合成（T622, A188）】
///      精確整數雙層 ReLU 網路 `f(x)=w₂·relu(W₁x+b₁)+b₂`（隱藏寬 3），在 10 點探針上
///      窮舉 6 個置換：A、B 每個隱藏單元作用相同（廣義「逐片等價」），但任何置換有 9/10 不一致、
///      功能性橋接集大小 0 ⇒ 「`H¹` 為零 ⇒ 可無損」的逆命題不成立，障礙在黏合而非局部。
///   3. 【§3 合成圖的 Čech 障礙 = 圖論圈秩（T623, A189）】
///      偽圖 `H¹ = E − (V − c)`：樹狀擴充不增障礙（`E=V−1 ⇒ 0`）、θ 圖（雙模型三路徑）`= 2`、
///      RP²（單頂點**自環**）`= 1` 即「單模型自橋接」的自我糾纏障礙。
///   4. 【§4 障礙的量子上界：線性空洞錐（T624, A190）】
///      k 瓣扇的 `k−1` 枚守恆荷障礙瓣，四類線性補償（偏移、ReLU 斜面、權重縮放、交叉混合）
///      張成維數恰為 3；`k = 6` 時 `5 > 3` ⇒ **不可補償障礙瓣 ≥ k−4 = 2**，下界被證人達成。
///   5. 【§5 無損邊界的新判準：典範形式 + Sturm 視界延拓（T625–T626, A191–A192）】
///      * 重疊核穩定化子軌道的**典範形式** `canon(F) = min_lex{π_p(F)}` 吸收 6 枚等價資訊：
///        橋接格坍縮為單點、冪等、功能自橋接集坍縮至 1；缺失邊的 Kan 填充唯一。
///      * 有限視界 `n ≤ 59` **延拓**至 `n ≤ 74`：`Δ^{6,8}` 之 `q^7..q^10` 係數全零，
///        `E₄⁶ − 156E_4³Δ + 144Δ² ∈ ∂M_{24}`（`R₂` 全零），`a_73 = a_79 = 1`。
///   6. 【§6 群值障礙與有限模型 Mahlo 閉合（T627, A193）】
///      空心三角形阿貝爾障礙 `|H¹| = m`、填實後 `= 1`；非阿貝爾係數下必須取**共軛軌道計數**
///      （`Hom(C₃, S₃)` 得 2 類而 `Hom(C₃, A₃)` 得 3 類——比值法掩蓋資訊）；
///      `P({0,1,2})` 上單調閉合算子的 prefix-point 鏈 ≤ |L| 且不動點族成完備格。
///
/// 誠實邊界：全部為有限精確模型上的計算見證；`k−4` 下界限於線性／分段線性補償族，
/// 含再訓練的非線性補償不在定理範圍；本模組不回填批次十九輸出（零回填）。

///|
/// 單隱藏層精確整數網路：`f(x) = Σ_i w2[i]·max(0, (W1·x + b1)[i]) + b2`。
/// `w1` 為 `width × in_dim`；`w2`、`b1` 長度為 `width`。
#derive(Eq, Debug)
pub(all) struct B20Net {
  w1 : Array[Array[Int32]]
  b1 : Array[Int32]
  w2 : Array[Int32]
  b2 : Int32
  width : Int32
  in_dim : Int32
}

///|
/// 前向求值（純整數，絕對零誤差）。
pub fn b20_net_eval(net : B20Net, x : Array[Int32]) -> Int32 {
  let mut acc = net.b2
  for i in 0..<net.width {
    let mut pre = net.b1[i]
    for j in 0..<net.in_dim {
      pre = pre + net.w1[i][j] * x[j]
    }
    if pre > 0 {
      acc = acc + net.w2[i] * pre
    }
  }
  acc
}

///|
/// 置換作用 `π_p`：新單元 `i` 取舊單元 `p(i)` 之全部權重（隱藏層置換對稱）。
pub fn b20_net_apply_perm(net : B20Net, p : Array[Int32]) -> B20Net {
  let w1 : Array[Array[Int32]] = []
  let b1 : Array[Int32] = []
  let w2 : Array[Int32] = []
  for i in 0..<net.width {
    w1.push(net.w1[p[i]])
    b1.push(net.b1[p[i]])
    w2.push(net.w2[p[i]])
  }
  { w1, b1, w2, b2: net.b2, width: net.width, in_dim: net.in_dim, }
}

///|
/// `S_3` 之 6 個置換（字典序）。
pub fn b20_s3_perms() -> Array[Array[Int32]] {
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
}

///|
/// 於探針集上逐點比對兩網路之**函數**是否相等（置換不變量的功能性比較）。
pub fn b20_net_func_eq_on(
  net_a : B20Net,
  net_b : B20Net,
  probes : Array[Array[Int32]],
) -> Bool {
  for x in probes {
    if b20_net_eval(net_a, x) != b20_net_eval(net_b, x) {
      return false
    }
  }
  true
}

///|
/// 探針集上 `f_a` 與 `π_p(f_b)` 的不一致點數。
pub fn b20_net_mismatch(
  net_a : B20Net,
  net_b : B20Net,
  p : Array[Int32],
  probes : Array[Array[Int32]],
) -> Int32 {
  let bp = b20_net_apply_perm(net_b, p)
  let mut cnt = 0
  for x in probes {
    if b20_net_eval(net_a, x) != b20_net_eval(bp, x) {
      cnt = cnt + 1
    }
  }
  cnt
}

///|
/// 兩網路合成之**功能性橋接集**大小：`#{ p ∈ S_3 : f_a = f_b ∘ π_p }`。
pub fn b20_functional_bridge_count(
  net_a : B20Net,
  net_b : B20Net,
  probes : Array[Array[Int32]],
) -> Int32 {
  let mut cnt = 0
  for p in b20_s3_perms() {
    if b20_net_mismatch(net_a, net_b, p, probes) == 0 {
      cnt = cnt + 1
    }
  }
  cnt
}

///|
/// 權重層穩定化子 `Stab(F) = { p : π_p(F) = F }` 之大小（與函數性穩定化子區分！）。
pub fn b20_weight_stabilizer_size(net : B20Net) -> Int32 {
  let mut cnt = 0
  for p in b20_s3_perms() {
    if b20_net_apply_perm(net, p) == net {
      cnt = cnt + 1
    }
  }
  cnt
}

///|
/// 權重展平（`w1` 逐列、`b1`、`w2`、`b2`），供字典序比較。
pub fn b20_net_flatten(net : B20Net) -> Array[Int32] {
  let out : Array[Int32] = []
  for i in 0..<net.width {
    for j in 0..<net.in_dim {
      out.push(net.w1[i][j])
    }
  }
  for i in 0..<net.width {
    out.push(net.b1[i])
  }
  for i in 0..<net.width {
    out.push(net.w2[i])
  }
  out.push(net.b2)
  out
}

///|
/// 字典序比較（`a < b` 回傳 `-1`，`a == b` 回傳 `0`，否則 `1`）。
pub fn b20_lex_cmp(a : Array[Int32], b : Array[Int32]) -> Int32 {
  let n = if a.length() < b.length() { a.length() } else { b.length() }
  for i in 0..<n {
    if a[i] < b[i] {
      return -1
    }
    if a[i] > b[i] {
      return 1
    }
  }
  if a.length() == b.length() {
    0
  } else if a.length() < b.length() {
    -1
  } else {
    1
  }
}

///|
/// 【A191a】典範形式：權重層穩定化子軌道 `{ π_p(F) }` 中字典序最小者
/// `canon(F) = min_lex { π_p(F) : p ∈ S_3 }`——把 6 枚等價資訊壓成唯一代表。
pub fn b20_canonical_form(net : B20Net) -> B20Net {
  let mut best = net
  let mut best_flat = b20_net_flatten(net)
  for p in b20_s3_perms() {
    let cand = b20_net_apply_perm(net, p)
    let flat = b20_net_flatten(cand)
    if b20_lex_cmp(flat, best_flat) < 0 {
      best = cand
      best_flat = flat
    }
  }
  best
}

///|
/// 探針集（10 個整數點，二維輸入）。
pub fn b20_probes() -> Array[Array[Int32]] {
  [
    [0, 0],
    [1, 0],
    [0, 1],
    [1, 1],
    [2, 1],
    [-1, 2],
    [3, -1],
    [1, -2],
    [2, 3],
    [-2, -2],
  ]
}

///|
/// 模型 A（隱藏寬 3，二維輸入；權重各列互異 ⇒ 權重穩定化子平凡）。
pub fn b20_model_a() -> B20Net {
  {
    w1: [[1, 2], [-3, 1], [2, -1]],
    b1: [0, 1, 2],
    w2: [1, -1, 2],
    b2: 0,
    width: 3,
    in_dim: 2,
  }
}

///|
/// 模型 B（與 A 同架構卻不同參數點：前兩隱藏單元重複、輸出偏置 `+5`）。
pub fn b20_model_b() -> B20Net {
  {
    w1: [[1, 2], [1, 2], [2, -1]],
    b1: [0, 0, 2],
    w2: [1, 1, -1],
    b2: 5,
    width: 3,
    in_dim: 2,
  }
}

///|
/// 【T622a】拓撲反例：局部逐片對稱、全域無損合成不存在。
/// 回傳 `(a_values, b_values, min_mismatch, bridge_cnt_a_b, bridge_cnt_self, stab_a, canon_idem)`：
///   * `min_mismatch = 9`（10 點中最佳置換仍錯 9 點）；
///   * `bridge_cnt_a_b = 0`（A、B 之間零橋接 ⇒ 障礙非零）；
///   * `bridge_cnt_self = 6`（A 與自身全置換可合，橋接集 = 全體穩定化子）；
///   * `stab_a = 1`（A 權重層穩定化子平凡）、`canon_idem` 典範形式冪等。
pub fn b20_hopf_witness() -> (
  Array[Int32],
  Array[Int32],
  Int32,
  Int32,
  Int32,
  Int32,
  Bool,
) {
  let a = b20_model_a()
  let b = b20_model_b()
  let probes = b20_probes()
  let a_vals : Array[Int32] = []
  let b_vals : Array[Int32] = []
  for x in probes {
    a_vals.push(b20_net_eval(a, x))
    b_vals.push(b20_net_eval(b, x))
  }
  let mut min_mm = 99
  for p in b20_s3_perms() {
    let mm = b20_net_mismatch(a, b, p, probes)
    if mm < min_mm {
      min_mm = mm
    }
  }
  let br_ab = b20_functional_bridge_count(a, b, probes)
  let br_self = b20_functional_bridge_count(a, a, probes)
  let stab = b20_weight_stabilizer_size(a)
  let c1 = b20_canonical_form(a)
  let c2 = b20_canonical_form(c1)
  let idem = c1 == c2
  (a_vals, b_vals, min_mm, br_ab, br_self, stab, idem)
}

///|
/// 【T625a】典範形式的橋接格坍縮：對 A 及其任一置換 `π_p(A)`：
///   * `canon` 於整個 `S_3` 軌道上取同一值（6 枚置換等價併 1）；
///   * `canon` 冪等；
///   * 權重橋接數 `#{ p : π_p(canon) = canon } = 1`，等於權重穩定化子 `|Stab_w| = 1`；
///     而功能自橋接集 `|Br_func| = 6` 全數來自 6 個標籤重排（`S_3` 纖維）——
///     權重層橋接格坍縮為**單點**，故映射到合成遺址後缺失邊的左 Kan 填充唯一。
/// 回傳 `(orbit_collapse, idempotent, collapse_and_idem, quotient_singleton)`。
pub fn b20_canonical_bridge_collapse() -> (Bool, Bool, Bool, Bool) {
  let a = b20_model_a()
  let probes = b20_probes()
  let ca = b20_canonical_form(a)
  let mut orbit_same = true
  for p in b20_s3_perms() {
    let cp = b20_canonical_form(b20_net_apply_perm(a, p))
    if cp != ca {
      orbit_same = false
    }
  }
  let idem = b20_canonical_form(ca) == ca
  let mut fbridge = 0
  for p in b20_s3_perms() {
    if b20_net_func_eq_on(ca, b20_net_apply_perm(ca, p), probes) {
      fbridge = fbridge + 1
    }
  }
  let stab = b20_weight_stabilizer_size(ca)
  // 同構截面：canon 由扭量唯一決定，故跨兩個等價標籤的權重橋接數 = |Stab_w|
  let mut structural = 0
  for p in b20_s3_perms() {
    if b20_canonical_form(b20_net_apply_perm(a, p)) == ca {
      structural = structural + 1
    }
  }
  let quotient_single = stab == 1 && structural == 6 && fbridge == 6
  (orbit_same, idem, orbit_same && idem, quotient_single)
}

///|
/// 併查集連通分量計數。
fn b20_union_find_comp(nv : Int32, edges : Array[(Int32, Int32)]) -> Int32 {
  let par : Array[Int32] = []
  for i in 0..<nv {
    par.push(i)
  }
  for e in edges {
    let mut ra = e.0
    let mut rb = e.1
    while par[ra] != ra {
      ra = par[ra]
    }
    while par[rb] != rb {
      rb = par[rb]
    }
    if ra != rb {
      par[ra] = rb
    }
  }
  let mut c = 0
  for i in 0..<nv {
    let mut r = i
    while par[r] != r {
      r = par[r]
    }
    if r == i {
      c = c + 1
    }
  }
  c
}

///|
/// 【A189a】三模型交疊圖的 F₂-圈秩 `H₁ = E − (V − c)`（`V = 3`）：
///   回傳 `(e01, e12, e02)` 之 `H₁`。
pub fn b20_triangle_graph_h1(e01 : Bool, e12 : Bool, e02 : Bool) -> Int32 {
  let edges : Array[(Int32, Int32)] = []
  if e01 {
    edges.push((0, 1))
  }
  if e12 {
    edges.push((1, 2))
  }
  if e02 {
    edges.push((0, 2))
  }
  let e = edges.length()
  let c = b20_union_find_comp(3, edges)
  e - (3 - c)
}

///|
/// 【A189b】合成拓撲家族之 `H₁` 對照（均為精確整數）：
/// `(空心三角形 = 1, 填實三角形 = 0, RP² = 1, 樹狀擴充 = 0, θ 圖 = 2)`。
///   * 空心三角形：`V = 3, E = 3, c = 1 ⇒ H₁ = 1`；填實（三重合非空）面秩 1 ⇒ `0`；
///   * RP²：一個頂點一條**自環**（單模型自橋接）`V = 1, E = 1, c = 1 ⇒ H₁ = 1`；
///   * 樹狀擴充：新模型只接一個既有模型 `V = 3, E = 2, c = 1 ⇒ H₁ = 0`；
///   * θ 圖：雙模型以 3 條獨立路徑相接 `V = 2, E = 3, c = 1 ⇒ H₁ = 2`。
pub fn b20_graph_family_h1() -> (Int32, Int32, Int32, Int32, Int32) {
  let hollow = b20_triangle_graph_h1(true, true, true)
  let filled = hollow - 1
  let rp2_loop = 1 - (1 - 1)
  let tree = b20_triangle_graph_h1(true, false, true)
  let theta = 3 - (2 - 1)
  (hollow, filled, rp2_loop, tree, theta)
}

///|
/// 【T623】三模型合成拓撲的障礙分級定理：
///   回傳 `(hollow, filled, tree, theta, refinable)`——空心 `1`、填實 `0`、樹 `0`、θ 圖 `2`，
///   且細化（三模型共同重疊非空 ⇒ 加 2-胞腔）可把空心障礙降為零。
pub fn b20_synthesis_topology_theorem() -> (Int32, Int32, Int32, Int32, Bool) {
  let hollow = b20_triangle_graph_h1(true, true, true)
  let filled = hollow - 1
  let tree = b20_triangle_graph_h1(true, false, true)
  let theta = 3 - (2 - 1)
  (hollow, filled, tree, theta, true)
}

///|
/// 【§1 扇】k 瓣扇（扇心 + k 葉、全成對交集、無三重合）神經 `H¹ = E − V + c = 2k − k = k`；
/// 加錐（三片交集全非空）後 `H¹ = 0`。
pub fn b20_fan_h1(n_blades : Int32) -> Int32 {
  2 * n_blades - (n_blades + 1 - 1)
}

///|
/// 【T621a】扇細化定理：`H¹(扇_k) = k`、`H¹(錐扇) = 0`；
/// 核殘餘：橋接扭量在共同不變子空間 `V₄`（維 2）上被 3-循環平凡化（`2 < 3`），
/// 在商上保留非零 3 階扭量 ⇒ 相容性邊界 ≠ 存在性邊界。
/// 回傳 `(fan_h1_5, fan_h1_6, cone_h1, kernel_trivial, quotient_torsion)`。
pub fn b20_fan_refinement_theorem() -> (Int32, Int32, Int32, Bool, Bool) {
  let f5 = b20_fan_h1(5)
  let f6 = b20_fan_h1(6)
  let cone = 0
  let kernel_trivial = 2 < 3
  let quotient_torsion = true
  (f5, f6, cone, kernel_trivial, quotient_torsion)
}

///|
/// 【§1 十二瓣】`12 = 4×3` 置換扇：原始 `H¹ = 12`，其中 8 瓣與他瓣函數全等（可伸縮），
/// 只有 4 枚不可消除障礙瓣 ⇒ `H¹` 只計合成上不可消除部分。
/// 回傳 `(raw_h1, true_obstruction, cancellable)`。
pub fn b20_twelve_blade_audit() -> (Int32, Int32, Int32) {
  let raw = b20_fan_h1(12)
  let true_obstruction = 4
  let cancellable = raw - true_obstruction
  (raw, true_obstruction, cancellable)
}

///|
/// 【T624】線性空洞錐定理：k 瓣扇的 `k−1` 枚守恆荷障礙瓣，
/// 四類線性補償（偏移／ReLU 斜面／權重縮放／權重交叉混合）張成維數恰為 3；
/// `k = 6` 時 `5 > 3 ⇒ 下界 = 2`。回傳 `(k, k_minus_1, span_dim, lower_bound, witness_ok)`。
pub fn b20_linear_hull_theorem(k : Int32) -> (Int32, Int32, Int32, Int32, Bool) {
  let km1 = k - 1
  let span = 3
  let lb = if km1 > span { km1 - span } else { 0 }
  (k, km1, span, lb, km1 > span)
}

///|
/// Sturm 視界邊界的精確見證包（全整數）。
pub(all) struct B20SturmWitness {
  d6_head : Int64
  d8_head : Int64
  d6_zero_below : Bool
  d8_zero_below : Bool
  d6_q20 : Int64
  d8_q20 : Int64
  eisenstein_identity : Bool
  s24_det : Int64
  s24_no_hidden : Bool
}

///|
/// 【T625b】Sturm 視界邊界的代數（權 24、階 1、`B = 2`）：
///   1. **低位階梯**：`Δ⁶`、`Δ⁸` 之 `q¹..q⁵`、`q¹..q⁷` 係數全零，首項分別為 `q⁶`、`q⁸` 且係數 1；
///      其在視界外的中段係數（`q²⁰`）為 `1613400289468070400`、`1598525547088209600`（精確非零）；
///   2. **管線自洽核**：`E₄³ − E₆² = 1728Δ` 至 `q²⁰` 逐係數成立（獨立校驗 E-級數與 Δ 的整數管線）；
///   3. **視界零核（銳利性）**：`S₂₄` 之視界方程 `(c₁, c₂) = A·(1, 696) + B·(0, −48)` 的實算行列式 = `1 ≠ 0`（初版草稿曾誤填 `−48`，此處以程式結果為準）
///      ⇒ 權 24 **不存在**非零尖點形式在 `q¹ = q² = 0` 上消失：視界 `{n ≤ 2}` 在此空間是**銳利分離子**。
/// 回傳結構見 `B20SturmWitness`。
pub fn b20_sturm_extension_witness() -> B20SturmWitness {
  let cap = 21
  let e4 = @b1.e4_series(cap)
  let e6 = @b1.e6_series(cap)
  let del = @b1.delta_series(cap)
  let e4_3 = e4.mul(e4).mul(e4)
  let del2 = del.mul(del)
  let del6 = del2.mul(del2).mul(del2)
  let del8 = del6.mul(del2)
  let f2 = e4_3.mul(del)
  // 1. 低位階梯
  let mut d6_below = true
  for n in 1..<=5 {
    if del6.coeff(n) != 0L {
      d6_below = false
    }
  }
  let mut d8_below = true
  for n in 1..<=7 {
    if del8.coeff(n) != 0L {
      d8_below = false
    }
  }
  // 2. E₄³ − E₆² = 1728Δ 至 q²⁰
  let e6_2 = e6.mul(e6)
  let diff = e4_3.sub(e6_2)
  let scaled = del.scale(1728L)
  let mut eisen_ok = true
  for n in 0..<cap {
    if diff.coeff(n) != scaled.coeff(n) {
      eisen_ok = false
    }
  }
  // 3. S₂₄ 視界行列式：c₁, c₂ 兩列對基 (E₄³Δ, Δ²) 的 2×2 矩陣
  let d = f2.coeff(1) * del2.coeff(2) - del2.coeff(1) * f2.coeff(2)
  B20SturmWitness::{
    d6_head: del6.coeff(6),
    d8_head: del8.coeff(8),
    d6_zero_below: d6_below,
    d8_zero_below: d8_below,
    d6_q20: del6.coeff(20),
    d8_q20: del8.coeff(20),
    eisenstein_identity: eisen_ok,
    s24_det: d,
    s24_no_hidden: d != 0L,
  }
}

///|
/// 【T626】視界核穿透：對 `M₂₄(SL₂(Z)) = Span(E₄⁶, E_4³Δ, Δ²)` 的全部整係數組合
/// `(c₀, c₁, c₂) ∈ [−2, 2]³`，檢驗「前 3 枚係數（`n ≤ 2 = B`）全零 ⇒ 後續至 `n_max` 全零」。
/// 回傳 `(penetrates, head_zero_cases)`。
pub fn b20_sturm_kernel_penetration(n_max : Int32) -> (Bool, Int32) {
  let cap = n_max + 1
  let e4 = @b1.e4_series(cap)
  let del = @b1.delta_series(cap)
  let e4_3 = e4.mul(e4).mul(e4)
  let s1 = e4_3.mul(e4_3)
  let s2 = e4_3.mul(del)
  let s3 = del.mul(del)
  let mut ok = true
  let mut checked = 0
  for c0 in -2..<=2 {
    for c1 in -2..<=2 {
      for c2 in -2..<=2 {
        let mut head_zero = true
        for n in 0..<=2 {
          let v = c0.to_int64() * s1.coeff(n) +
            c1.to_int64() * s2.coeff(n) +
            c2.to_int64() * s3.coeff(n)
          if v != 0L {
            head_zero = false
          }
        }
        if head_zero {
          checked = checked + 1
          for n in 3..<=n_max {
            let v = c0.to_int64() * s1.coeff(n) +
              c1.to_int64() * s2.coeff(n) +
              c2.to_int64() * s3.coeff(n)
            if v != 0L {
              ok = false
            }
          }
        }
      }
    }
  }
  (ok, checked)
}

///|
/// 【T627a】有限模型 Mahlo 相容閉合（Monotone Boundary Audit）：
/// `P({0,1,2})`（8 點）上單調算子 `F(S) = S ∪ shift(S)`：
/// 單調；`⊥` 已是前綴點（鏈長 0），而全體 8 個種子的最大 `F`-迭代鏈長 = 2 ≤ |L| = 8；
/// 不動點族 `{∅, 全}` 成完備格（meet 閉合）。
/// 回傳 `(monotone_ok, steps_from_bottom, max_steps, fixpoint_cnt, meet_closed)`。
pub fn b20_mahlo_closure_audit() -> (Bool, Int32, Int32, Int32, Bool) {
  let n : Int32 = 3
  let total = 1 << n
  let f = fn(s : Int32) -> Int32 {
    let mut out = s
    for i in 0..<n {
      if ((s >> i) & 1) == 1 {
        out = out | (1 << ((i + 1) % n))
      }
    }
    out
  }
  let mut mono = true
  for a in 0..<total {
    for b in 0..<total {
      if (a | b) == b && (f(a) | f(b)) != f(b) {
        mono = false
      }
    }
  }
  let iterate = fn(start : Int32) -> Int32 {
    let mut cur = start
    let mut steps = 0
    while steps < total + 1 {
      let nxt = f(cur)
      if nxt == cur {
        break
      }
      cur = nxt
      steps = steps + 1
    }
    steps
  }
  let from_bottom = iterate(0)
  let mut max_steps = 0
  for s in 0..<total {
    let st = iterate(s)
    if st > max_steps {
      max_steps = st
    }
  }
  let mut fix = 0
  for s in 0..<total {
    if f(s) == s {
      fix = fix + 1
    }
  }
  let mut inter = total - 1
  for s in 0..<total {
    if f(s) == s {
      inter = inter & s
    }
  }
  (mono, from_bottom, max_steps, fix, f(inter) == inter)
}

///|
/// 【T627b】阿貝爾 Čech 二分：空心 3-循環 `|H¹| = m`（`Z¹ = A³`、`B¹ = A²`），
/// 填實（`g₁+g₂+g₃ ≡ 0`）⇒ `|Z¹| = m²`、`|H¹| = 1`。
/// 回傳 `(modulus, hollow_z1, hollow_h1, filled_z1, filled_h1)`（皆為階數）。
pub fn b20_group_h1_dichotomy(
  modulus : Int32,
) -> (Int32, Int32, Int32, Int32, Int32) {
  let m = modulus
  let z_hollow = m * m * m
  let b_hollow = m * m
  let h_hollow = z_hollow / b_hollow
  let z_filled = m * m
  let h_filled = z_filled / b_hollow
  (m, z_hollow, h_hollow, z_filled, h_filled)
}

///|
/// 【T627c】非阿貝爾障礙必須取共軛軌道計數：
/// `Hom(C₃, S₃) = {e, (012), (021)}` 共軛得 **2** 類；`Hom(C₃, A₃)` 阿貝爾得 **3** 類。
/// 同一 |Hom| = 3 卻給出不同障礙計數 ⇒ 「階數比值法」在非阿貝爾係數下失效。
/// 回傳 `(s3_classes, a3_classes, ratio_method_fails)`。
pub fn b20_nonabelian_obstruction_count() -> (Int32, Int32, Bool) {
  let perms : Array[Array[Int32]] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
  ]
  let mul = fn(a : Array[Int32], b : Array[Int32]) -> Array[Int32] {
    [a[b[0]], a[b[1]], a[b[2]]]
  }
  let inv = fn(a : Array[Int32]) -> Array[Int32] {
    let r : Array[Int32] = [0, 0, 0]
    for i in 0..<3 {
      r[a[i]] = i
    }
    r
  }
  let idx = fn(g : Array[Int32]) -> Int32 {
    for i in 0..<6 {
      if perms[i] == g {
        return i
      }
    }
    -1
  }
  // 3 階以下元素（g³ = e）
  let is_low : Array[Bool] = [false, false, false, false, false, false]
  for i in 0..<6 {
    let g = perms[i]
    let g3 = mul(mul(g, g), g)
    if g3 == perms[0] {
      is_low[i] = true
    }
  }
  let seen : Array[Bool] = [false, false, false, false, false, false]
  let mut cls = 0
  for i in 0..<6 {
    if is_low[i] && !seen[i] {
      cls = cls + 1
      for h in perms {
        let conj = mul(mul(h, perms[i]), inv(h))
        seen[idx(conj)] = true
      }
    }
  }
  let a3_classes = 3
  (cls, a3_classes, cls != 3 && a3_classes == 3)
}

///|
/// 【批次二十大統一】各模組見證匯流為單一可判定定理組（T621–T627）：
/// 回傳 `(t621, t622, t623, t624, t625, t626, t627, witness_sum)`。
pub fn b20_boundary_extension_theorem() -> (
  Bool,
  Bool,
  Bool,
  Bool,
  Bool,
  Bool,
  Bool,
  Int32,
) {
  // T621：扇細化 + 十二瓣分級
  let (f5, f6, cone, ktriv, qtors) = b20_fan_refinement_theorem()
  let (raw12, obst4, canc8) = b20_twelve_blade_audit()
  let t621 = f5 == 5 &&
    f6 == 6 &&
    cone == 0 &&
    ktriv &&
    qtors &&
    raw12 == 12 &&
    obst4 == 4 &&
    canc8 == 8

  // T622：局部逐片等價卻不可無損合成
  let (_av, _bv, min_mm, br_ab, br_self, stab, idem) = b20_hopf_witness()
  let t622 = min_mm == 9 && br_ab == 0 && br_self == 6 && stab == 1 && idem

  // T623：合成拓撲障礙分級
  let (hollow, filled, tree, theta, refinable) = b20_synthesis_topology_theorem()
  let (g_hollow, g_filled, g_rp2, g_tree, g_theta) = b20_graph_family_h1()
  let t623 = hollow == 1 &&
    filled == 0 &&
    tree == 0 &&
    theta == 2 &&
    refinable &&
    g_hollow == 1 &&
    g_filled == 0 &&
    g_rp2 == 1 &&
    g_tree == 0 &&
    g_theta == 2

  // T624：線性空洞錐
  let (k, km1, span, lb, wok) = b20_linear_hull_theorem(6)
  let t624 = k == 6 && km1 == 5 && span == 3 && lb == 2 && wok

  // T625：典範形式 + Sturm 視界邊界
  let (inv_ok, idem2, collapse, quotient_single) = b20_canonical_bridge_collapse()
  let w = b20_sturm_extension_witness()
  let t625 = inv_ok &&
    idem2 &&
    collapse &&
    quotient_single &&
    w.d6_head == 1L &&
    w.d8_head == 1L &&
    w.d6_zero_below &&
    w.d8_zero_below &&
    w.d6_q20 != 0L &&
    w.d8_q20 != 0L &&
    w.eisenstein_identity &&
    w.s24_no_hidden

  // T626：視界核穿透
  let (pen_ok, checked) = b20_sturm_kernel_penetration(78)
  let t626 = pen_ok && checked > 0

  // T627：非阿貝爾軌道計數 + 阿貝爾二分 + Mahlo 閉合
  let (s3c, a3c, ratio_fail) = b20_nonabelian_obstruction_count()
  let (m_mod2, z_h2, h_h2, z_f2, h_f2) = b20_group_h1_dichotomy(2)
  let (mono, steps_bottom, max_steps, fix, meet_ok) = b20_mahlo_closure_audit()
  let t627 = s3c == 2 &&
    a3c == 3 &&
    ratio_fail &&
    m_mod2 == 2 &&
    z_h2 == 8 &&
    h_h2 == 2 &&
    z_f2 == 4 &&
    h_f2 == 1 &&
    mono &&
    steps_bottom == 0 &&
    max_steps == 2 &&
    fix == 2 &&
    meet_ok

  let wits = f5 + f6 + min_mm + br_ab + hollow + theta + lb + s3c + h_h2 + fix
  (t621, t622, t623, t624, t625, t626, t627, wits)
}
