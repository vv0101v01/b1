///|
/// synth20.mbt — 批次二十一·模組 6：自主演算法合成的可判定化（方向 1–6 的機器可檢規格）。
///
/// 把「合成器」定義為一組**規格 + 見證**：
///   規格 = 輸入輸出簽名 + 不變量（I1–I4），見證 = 有限精確模型上的計數。
/// 本模組以批次二十一的判準作為規格來源，逐條自動檢核；
/// 任何規格失敗即回報 `[FAIL]`，可作為 `cmd/synth` 的 CI 擴充。
///
/// I1（拓撲規格）：`E = V − 1 ⇒ H¹ = 0`；`H¹ = E − V + c` 對全部測試拓撲成立。
/// I2（置換規格）：`S_w` 的閉路可解比例 = `(w!)² / (w!)³ = 1/w!`；
///     `w = 3` 時 36/216、`w = 4` 時 13824·?——以實算為準。
/// I3（視界規格）：`B(k) = dim M_k − 1`；方形視界矩陣行列式非零。
/// I4（分層規格）：真懸掛流形而捏合非流形，`b₂` 由 1 跳到 `n`。

///|
/// 一條合成規格的檢核結果。
#derive(Debug)
pub(all) struct SynthSpecResult {
  id : String
  ok : Bool
  detail : String
}

///|
/// 執行全部規格，回傳失敗數並印出報告。
pub fn run_synth_specs() -> Int32 {
  let results : Array[SynthSpecResult] = []
  // I1
  let tree = @b21.b21_betti_f2(4, [(0, 1), (1, 2), (2, 3)], [])
  let tri_edges : Array[(Int32, Int32)] = [(0, 1), (1, 2), (0, 2)]
  let tri = @b21.b21_betti_f2(3, tri_edges, [])
  let i1 = tree.1 == 0 && tri.1 == 1
  results.push(SynthSpecResult::{
    id: "I1",
    ok: i1,
    detail: "樹 H¹=" +
    tree.1.to_string() +
    "、空心三角 H¹=" +
    tri.1.to_string(),
  })
  // I2
  let (w3, tot3, bad3) = @b21.b21_cycle_inconsistency_by_width(3)
  let (w4, tot4, bad4) = @b21.b21_cycle_inconsistency_by_width(4)
  let i2 = w3 == 3 && tot3 - bad3 == 36 && w4 == 4 && tot4 - bad4 == 576
  results.push(SynthSpecResult::{
    id: "I2",
    ok: i2,
    detail: "可解數 w=3: " +
    (tot3 - bad3).to_string() +
    "/" +
    tot3.to_string() +
    "，w=4: " +
    (tot4 - bad4).to_string() +
    "/" +
    tot4.to_string(),
  })
  // I3
  let (b24, b28, d24, d28, same) = @b21.b21_view_sharpness()
  let i3 = b24 == 2 && b28 == 2 && d24 && d28 && same
  results.push(SynthSpecResult::{
    id: "I3",
    ok: i3,
    detail: "B(24)=" +
    b24.to_string() +
    "、B(28)=" +
    b28.to_string() +
    "、行列式皆非零",
  })
  // I4
  let (cs, cc, csu, b2s, b2p, sm, pm) = @b21.b21_cone_accounting(5)
  let i4 = cs == 0 && cc == 1 && csu == 2 && b2s == 1 && b2p == 5 && sm && !pm
  results.push(SynthSpecResult::{
    id: "I4",
    ok: i4,
    detail: "χ 0→1→2、b₂ 1→5、流形 是/否",
  })
  let mut fails = 0
  println("=== synth specs（批次二十一規格） ===")
  for r in results {
    println((if r.ok { "[PASS] " } else { "[FAIL] " }) + r.id + "  " + r.detail)
    if !r.ok {
      fails = fails + 1
    }
  }
  println("=== spec failures = " + fails.to_string() + " ===")
  fails
}
