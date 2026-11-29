///|
/// synthesis_criteria.mbt — 批次二十一·模組 6：合成判準的端到端匯流（T644）。
///
/// 把方向 1–6 的六個判準串成單一可判定結論，供 `cmd/main`、`cmd/tools synthesize`
/// 與白盒測試三方共用同一真理來源：
///
///   (C1) 拓撲判準：新模型只接一個既有模型（`E = V − 1`）⇒ `H¹ = 0`；
///   (C2) 置換判準：三邊乘積的 Burnside 不一致上界；`S₃` 可解比例 `1/36`；
///   (C3) 視界判準：`B(k) = dim M_k − 1`，且視界矩陣行列式非零（銳利）；
///   (C4) 分層判準：`b₁ + b₂` 在細化下守恆（障礙搬遷而非消失）；
///   (C5) 對齊判準：伽羅瓦類數與 Burnside 軌道數一致；
///   (C6) 誠實判準：分類帳 `Framework ≥ 1 ∧ Residual ≥ 1`。
///
/// T644 回傳六判準的布林串與一個總見證計數。

///|
/// 單一判準的判定結果。
#derive(Eq, Debug)
pub(all) struct B21Criterion {
  id : String
  ok : Bool
  witness : Int32
}

///|
/// 【T644】六判準匯流：回傳 `(criteria, all_ok, witness_sum)`。
pub fn b21_synthesis_criteria() -> (Array[B21Criterion], Bool, Int32) {
  // C1：樹狀擴充（3 點、2 邊、1 塊）H¹ = E − (V − c) = 0；空心三角 = 1
  let tree_h1 = b21_betti_f2(3, [(0, 1), (1, 2)], [])
  let hollow_edges : Array[(Int32, Int32)] = [(0, 1), (1, 2), (0, 2)]
  let hollow_h1 = b21_betti_f2(3, hollow_edges, [])
  let c1_ok = tree_h1.1 == 0 && hollow_h1.1 == 1
  // C2：S3 三循環一致 36/216（可解比例 1/36）
  let (total, consistent, _, _) = b21_cycle_inconsistency_w3()
  let c2_ok = total == 216 && consistent == 36
  // C3：視界銳利
  let (b24, b28, d24, d28, same_b) = b21_view_sharpness()
  let c3_ok = b24 == 2 && b28 == 2 && d24 && d28 && same_b
  // C4：障礙搬遷與分層退化
  let (chi_s, chi_c, chi_su, b2s, b2p, susm, pinm) = b21_cone_accounting(5)
  let c4_ok = chi_s == 0 &&
    chi_c == 1 &&
    chi_su == 2 &&
    b2s == 1 &&
    b2p == 5 &&
    susm &&
    !pinm
  // C5：伽羅瓦與 Burnside
  let (s3_cls, v4_cls, s3_subs, v4_subs) = b21_galois_correspondence_counts()
  let (nat_orb, reg_orb, _, _) = b21_burnside_witness()
  let c5_ok = s3_cls == 4 &&
    v4_cls == 5 &&
    s3_subs == 6 &&
    v4_subs == 5 &&
    nat_orb == 1 &&
    reg_orb == 1
  // C6：誠實閉環
  let (_, fcnt, rcnt, honest) = b21_honest_closure()
  let c6_ok = honest && fcnt >= 1 && rcnt >= 1
  let criteria : Array[B21Criterion] = [
    { id: "C1", ok: c1_ok, witness: hollow_h1.1 - tree_h1.1, },
    { id: "C2", ok: c2_ok, witness: consistent, },
    { id: "C3", ok: c3_ok, witness: b24, },
    { id: "C4", ok: c4_ok, witness: b2p, },
    { id: "C5", ok: c5_ok, witness: s3_cls + v4_cls, },
    { id: "C6", ok: c6_ok, witness: fcnt + rcnt, },
  ]
  let mut all_ok = true
  let mut sum = 0
  for c in criteria {
    if !c.ok {
      all_ok = false
    }
    sum = sum + c.witness
  }
  (criteria, all_ok, sum)
}
