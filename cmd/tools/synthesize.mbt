///|
/// synthesize.mbt — 批次二十一·方向 2：合成拓撲守門（CI 可執行）
///
/// `moon run cmd/tools --target native -- synthesize --check`：
/// 逐條檢查「合成判準」，任何一條不成立就回報 `[FAIL]` 並以非零語義結束（CI 以 grep 判定）。
///
/// 判準：
///   S1 樹狀擴充 `E = V − 1` ⇒ `H¹ = 0`（空心三角對照 `H¹ = 1`）
///   S2 深度障礙堆：單層 `0`、`L ≥ 1` 非零（深度是真正來源）
///   S3 視界銳利性：`B(24) = B(28) = 2` 且行例式非零
///   S4 分層守恆：`b₁ + b₂` 在 `shell → 錐` 細化下不變
///   S5 誠實閉環：分類帳 `Framework ≥ 1` 且 `Residual ≥ 1`

///|
/// 跑到 run_synthesize，逐條印出並回傳失敗數。
pub fn run_synthesize() -> Int32 {
  let mut fails = 0
  println("=== synthesize --check：合成判準守門 ===")
  // S1
  let tree = @b21.b21_betti_f2(3, [(0, 1), (1, 2)], [])
  let hollow_edges : Array[(Int32, Int32)] = [(0, 1), (1, 2), (0, 2)]
  let hollow = @b21.b21_betti_f2(3, hollow_edges, [])
  let s1 = tree.1 == 0 && hollow.1 == 1
  println(
    (if s1 { "[PASS] " } else { "[FAIL] " }) +
    "S1 樹狀擴充 H¹=" +
    tree.1.to_string() +
    "（空心三角 H¹=" +
    hollow.1.to_string() +
    "）",
  )
  if !s1 {
    fails = fails + 1
  }
  // S2
  let (_, per, stacked, wit) = @b21.b21_obstruction_bundle(3)
  let s2 = per == 1 && stacked == 3 && wit
  println(
    (if s2 { "[PASS] " } else { "[FAIL] " }) +
    "S2 障礙堆：單層 " +
    per.to_string() +
    "、L=3 總 " +
    stacked.to_string(),
  )
  if !s2 {
    fails = fails + 1
  }
  // S3
  let (b24, b28, d24, d28, same) = @b21.b21_view_sharpness()
  let s3 = b24 == 2 && b28 == 2 && d24 && d28 && same
  println(
    (if s3 { "[PASS] " } else { "[FAIL] " }) +
    "S3 視界銳利 B(24)=" +
    b24.to_string() +
    " B(28)=" +
    b28.to_string(),
  )
  if !s3 {
    fails = fails + 1
  }
  // S4
  let (chi_s, chi_c, chi_su, b2s, b2p, susm, pinm) = @b21.b21_cone_accounting(5)
  let s4 = chi_s == 0 &&
    chi_c == 1 &&
    chi_su == 2 &&
    b2s == 1 &&
    b2p == 5 &&
    susm &&
    !pinm
  println(
    (if s4 { "[PASS] " } else { "[FAIL] " }) +
    "S4 分層：χ 0→1→2；b₂ 真懸掛=" +
    b2s.to_string() +
    "、捏合=" +
    b2p.to_string() +
    "；流形性 真懸掛=" +
    (if susm { "是" } else { "否" }) +
    "/捏合=" +
    (if pinm { "是" } else { "否" }),
  )
  if !s4 {
    fails = fails + 1
  }
  // S5
  let (_, fcnt, rcnt, honest) = @b21.b21_honest_closure()
  let s5 = fcnt >= 1 && rcnt >= 1 && honest
  println(
    (if s5 { "[PASS] " } else { "[FAIL] " }) +
    "S5 誠實閉環 Framework=" +
    fcnt.to_string() +
    " Residual=" +
    rcnt.to_string(),
  )
  if !s5 {
    fails = fails + 1
  }
  println(
    "=== " +
    (if fails == 0 {
      "全部通過"
    } else {
      "有 " + fails.to_string() + " 條失敗"
    }) +
    " ===",
  )
  fails
}
