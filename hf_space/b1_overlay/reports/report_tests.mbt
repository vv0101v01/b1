///|
/// report_tests.mbt — 報告層的契約測試（集中一處，隨報告套件一起跑）。
///
/// 為什麼要搬出各批白盒測試：拆分資料夾後，模組套件不應依賴報告套件，
/// 否則會形成「拓撲斯 → 報告 → 拓撲斯」這種套件循環。報告的整體檢查
/// 因此集中在報告套件內的同名測試（批次三／四／九／十／十一）。

///|
/// 批次三報告：零 FAIL。
test "theorem3_report_all_pass" {
  let out = report3()
  assert_eq(b_sh_count_sub(out, "[FAIL]"), 0)
}

///|
/// 批次四報告：零 FAIL。
test "theorem4_report_all_pass" {
  let out = report4()
  assert_eq(b_sh_count_sub(out, "[FAIL]"), 0)
}

///|
/// 批次九報告：零 FAIL 且 PASS ≥ 60。
test "w9_report_all_green" {
  let r = report9()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_true(b_sh_count_sub(r, "[PASS]") >= 60)
}

///|
/// 批次十報告：零 FAIL、PASS ≥ 45、標題與統計格式正確。
test "batch10_report" {
  let r = report10()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_true(b_sh_count_sub(r, "[PASS]") >= 45)
  assert_true(
    @common.b_sh_contains(
      r, "批次十實驗報告（T349–T380、A49–A56）",
    ),
  )
  assert_true(@common.b_sh_contains(r, "PASS = "))
  assert_true(@common.b_sh_contains(r, "框架假設"))
  assert_true(@common.b_sh_contains(r, "負見證"))
  assert_true(@common.b_sh_contains(r, "A56"))
}

///|
/// 批次十一報告：零 FAIL、PASS ≥ 40、標題與統計格式正確。
test "batch11_report" {
  let r = report11()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_true(b_sh_count_sub(r, "[PASS]") >= 40)
  assert_true(
    @common.b_sh_contains(
      r, "批次十一實驗報告（T381–T410、A57–A64）",
    ),
  )
  assert_true(@common.b_sh_contains(r, "PASS = "))
  assert_true(@common.b_sh_contains(r, "框架假設／限制"))
  assert_true(@common.b_sh_contains(r, "負見證"))
  assert_true(@common.b_sh_contains(r, "A64"))
}

///|
/// 批次十六報告：零 FAIL、PASS = 48、標題與誠實閉環正確。
test "batch16_report" {
  let r = report16()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_eq(b_sh_count_sub(r, "[PASS]"), 48)
  assert_true(
    @common.b_sh_contains(
      r, "批次十六實驗報告（T498–T525、A106–A125）",
    ),
  )
  assert_true(@common.b_sh_contains(r, "PASS = 48"))
  assert_true(@common.b_sh_contains(r, "GA-2"))
  assert_true(@common.b_sh_contains(r, "A125"))
}

///|
/// 批次十七報告：零 FAIL、PASS = 50、標題與誠實閉環正確。
test "batch17_report" {
  let r = report17()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_eq(b_sh_count_sub(r, "[PASS]"), 50)
  assert_true(
    @common.b_sh_contains(
      r, "批次十七實驗報告（T526–T555、A126–A145）",
    ),
  )
  assert_true(@common.b_sh_contains(r, "PASS = 50"))
  assert_true(@common.b_sh_contains(r, "GA-2"))
  assert_true(@common.b_sh_contains(r, "A145"))
}

///|
/// 批次十八報告：零 FAIL、PASS = 50、標題與誠實閉環正確。
test "batch18_report" {
  let r = report18()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_eq(b_sh_count_sub(r, "[PASS]"), 50)
  assert_true(
    @common.b_sh_contains(
      r, "批次十八實驗報告（T556–T585、A146–A165）",
    ),
  )
  assert_true(@common.b_sh_contains(r, "PASS = 50"))
  assert_true(@common.b_sh_contains(r, "T585"))
  assert_true(@common.b_sh_contains(r, "A165"))
}

///|
/// 批次十九報告：零 FAIL、PASS = 56、標題與誠實閉環正確。
test "batch19_report" {
  let r = report19()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_eq(b_sh_count_sub(r, "[PASS]"), 56)
  assert_true(
    @common.b_sh_contains(
      r, "批次十九實驗報告（T586–T620、A166–A186）",
    ),
  )
  assert_true(@common.b_sh_contains(r, "PASS = 56"))
  assert_true(@common.b_sh_contains(r, "GA-2"))
  assert_true(@common.b_sh_contains(r, "T620"))
  assert_true(@common.b_sh_contains(r, "A186"))
}

///|
/// 批次二十報告：零 FAIL、PASS = 15、標題與誠實邊界正確。
test "batch20_report" {
  let r = report20()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_eq(b_sh_count_sub(r, "[PASS]"), 15)
  assert_true(
    @common.b_sh_contains(
      r, "批次二十實驗報告（T621–T627、A187–A193）",
    ),
  )
  assert_true(@common.b_sh_contains(r, "PASS = 15"))
  assert_true(@common.b_sh_contains(r, "T621"))
  assert_true(@common.b_sh_contains(r, "A193"))
  assert_true(@common.b_sh_contains(r, "零回填批次十九"))
}

///|
/// 批次二十一報告：零 FAIL、PASS = 24、標題與誠實邊界正確。
test "batch21_report" {
  let r = report21()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_eq(b_sh_count_sub(r, "[PASS]"), 24)
  assert_true(
    @common.b_sh_contains(
      r, "批次二十一實驗報告（T628–T644、A194–A200）",
    ),
  )
  assert_true(@common.b_sh_contains(r, "PASS = 24"))
  assert_true(@common.b_sh_contains(r, "T644"))
  assert_true(@common.b_sh_contains(r, "A200"))
  assert_true(@common.b_sh_contains(r, "零回填批次二十"))
}

///|
/// 批次二十二報告：零 FAIL、PASS = 30、標題與誠實閉環正確。
test "batch22_report" {
  let r = report22()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_eq(b_sh_count_sub(r, "[PASS]"), 30)
  assert_true(
    @common.b_sh_contains(
      r, "批次二十二實驗報告（T645–T664、A201–A210）",
    ),
  )
  assert_true(@common.b_sh_contains(r, "PASS = 30"))
  assert_true(@common.b_sh_contains(r, "T664"))
  assert_true(@common.b_sh_contains(r, "A210"))
  assert_true(@common.b_sh_contains(r, "零回填批次二十一"))
}

///|
/// 批次二十三報告：零 FAIL、PASS = 23、標題與誠實閉環正確。
test "batch23_report" {
  let r = report23()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_eq(b_sh_count_sub(r, "[PASS]"), 23)
  assert_true(
    @common.b_sh_contains(
      r, "批次二十三實驗報告（T665–T679、A211–A218）",
    ),
  )
  assert_true(@common.b_sh_contains(r, "PASS = 23"))
  assert_true(@common.b_sh_contains(r, "T679"))
  assert_true(@common.b_sh_contains(r, "A218"))
  assert_true(@common.b_sh_contains(r, "零回填批次二十二"))
}
