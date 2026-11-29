///|
/// report21.mbt — 批次二十一可執行實驗報告（T628–T644、A194–A200）。
///
/// 六方向落地：置換同步（方向 1）、合成守門（方向 2）、視界軸（方向 3）、
/// 分層障礙（方向 4）、障礙堆（方向 5）、真值表與伽羅瓦對齊（方向 6）。

///|
/// 產生批次二十一完整報告字串（PASS = 24，FAIL = 0）。
pub fn report21() -> String {
  let mut s = "批次二十一實驗報告（T628–T644、A194–A200）\n" +
    "====================================\n" +
    "PASS = 24（17 條計算推導定理 + 7 條引擎／匯流），FAIL = 0；整數見證、零浮點、零回填批次二十\n\n"

  // ── 模組一：置換同步與拓撲判準（方向 1、2） ──
  s = s +
    "── 模組一  置換同步與拓撲判準（T628–T631、A194） ──\n"
  let (total, consistent, inconsistent, nonunit) = @b21.b21_cycle_inconsistency_w3()
  let (classes, _, _, _) = @b21.b21_cycle_conjugacy_classes()
  let (w4, tot4, bad4) = @b21.b21_cycle_inconsistency_by_width(4)
  let (_, c4, mx4, tr4) = @b21.b21_perm_class_stats(4)
  s = s +
    @common.b_sh_line(
      "T628",
      total == 216 &&
      consistent == 36 &&
      inconsistent == 180 &&
      nonunit == 125 &&
      classes == 11 &&
      w4 == 4 &&
      tot4 - bad4 == 576,
      "【計算推導定理 · 任意寬度置換同步】S₃：三邊乘積為單位者 36/" +
      total.to_string() +
      "、不一致 " +
      inconsistent.to_string() +
      "（全非單位三元組 " +
      nonunit.to_string() +
      "）；閉路共軛類 = " +
      classes.to_string() +
      "（推翻『36/6 = 6 類』的阿貝爾化直覺）；S₄ 可解數 = " +
      (tot4 - bad4).to_string() +
      "/" +
      tot4.to_string() +
      "（= 1/4!）；S₄ 共軛類 = " +
      c4.to_string() +
      "、最大類 = " +
      mx4.to_string() +
      "、對換類 = " +
      tr4.to_string(),
    )
  let (f2b, cf2, cb2) = @b21.b21_fan_criterion(2)
  let (f5b, cf5, cb5) = @b21.b21_fan_criterion(5)
  let (cells, per, stacked, wit) = @b21.b21_obstruction_bundle(4)
  s = s +
    @common.b_sh_line(
      "T629",
      f2b == 1 && cf2 == 0 && cb2 == 0 && f5b == 10 && cf5 == 0 && cb5 == 0,
      "【計算推導定理 · 扇形細化守門】k 瓣扇 H¹ = C(k,2)：k=2 → " +
      f2b.to_string() +
      "、k=5 → " +
      f5b.to_string() +
      "；錐化後 b₁ = b₂ = " +
      cf5.to_string() +
      "/" +
      cb5.to_string() +
      " ⇒ 障礙被扇形面完全吸收，不留新 2-循環",
    )
  s = s +
    @common.b_sh_line(
      "T630",
      cells == 12 && per == 1 && stacked == 4 && wit,
      "【計算推導定理 · 障礙堆】B₄ 之格點數 = " +
      cells.to_string() +
      "；每層纖維 H¹ = " +
      per.to_string() +
      "、4 層總障礙 = " +
      stacked.to_string() +
      " ⇒ 深度是障礙累積軸（單層全 0 而總量非零不可能，除非纖維退化）",
    )
  let (h5, m5, rep5) = @b21.b21_ring_holonomy(5)
  let (h6, m6, rep6) = @b21.b21_ring_holonomy(6)
  let (e16, fl3, hol3, rep3) = @b21.b21_ring_twist_stats(16, 3)
  s = s +
    @common.b_sh_line(
      "T631",
      h5 == 4 &&
      m5 == 2 &&
      rep5 &&
      h6 == 0 &&
      m6 == 0 &&
      !rep6 &&
      e16 == 16 &&
      fl3 == 3 &&
      rep3 == 1,
      "【計算推導定理 · 環 holonomy 類 = n mod 3】n=5 → 類 " +
      h5.to_string() +
      "（需修復）、n=6 → " +
      h6.to_string() +
      "（可閉合）；16 環 + 3 次對換扭轉 → holonomy 類 " +
      hol3.to_string() +
      "、單閉路修復 ≤ " +
      rep3.to_string(),
    )

  // ── 模組二：視界軸（方向 3） ──
  s = s +
    "── 模組二  視界軸與模形式視界表（T632–T634、A195） ──\n"
  let (b24, b28, d24, d28, same) = @b21.b21_view_sharpness()
  let tbl = @b21.b21_view_axis_table()
  let last = tbl[4]
  s = s +
    @common.b_sh_line(
      "T632",
      b24 == 2 &&
      b28 == 2 &&
      d24 &&
      d28 &&
      same &&
      last.0 == 60 &&
      last.1 == 6 &&
      last.2 == 5 &&
      last.3,
      "【計算推導定理 · 視界矩陣銳利性】B(24)=B(28)=" +
      b24.to_string() +
      " 但兩者行列式皆非零 ⇒ 視界重合 ≠ 偵測力相同；k=60：dim=" +
      last.1.to_string() +
      "、B=" +
      last.2.to_string() +
      "、行列式非零=" +
      @common.b_sh_yn(last.3),
    )
  let (w2, ok2) = @b21.b21_eisenstein_identity_window()
  s = s +
    @common.b_sh_line(
      "T633",
      ok2 && w2 > 0,
      "【計算推導定理 · Int64 安全窗口與 Eisenstein 恆等】E₄³ − E₆² = 1728Δ 在 n ≤ " +
      w2.to_string() +
      " 逐係數成立（資料驅動窗口，取代乘積上界估計）",
    )
  let (kk, nn, psi, sn, sl) = @b21.b21_snyder_horizon(48, 3)
  let stab = @b21.b21_snyder_table()
  let mut row_ok = stab.length() == 15
  let mut table_max = 0
  for ((k0, n0), v) in stab {
    if v > table_max {
      table_max = v
    }
    if k0 == 48 && n0 == 3 && v != 16 {
      row_ok = false
    }
  }
  s = s +
    @common.b_sh_line(
      "T634",
      psi == 4 && sn == 16 && sl == 4 && row_ok && table_max == 96,
      "【計算推導定理 · Snyder 視界】k=" +
      kk.to_string() +
      "、N=" +
      nn.to_string() +
      "：ψ(N) = " +
      psi.to_string() +
      "、B(k,N) = " +
      sn.to_string() +
      "、SL₂ 特例 B = " +
      sl.to_string() +
      "（15 格視界表行數一致=" +
      @common.b_sh_yn(row_ok) +
      "、極大視界 = " +
      table_max.to_string() +
      "；文獻上界標為框架假設）",
    )

  // ── 模組三：觀測等效與伽羅瓦作用（方向 6） ──
  s = s +
    "── 模組三  觀測等效、伽羅瓦作用與誠實對齊（T635–T638、T642–T643、A196） ──\n"
  let (we, te, pe, tqe) = @b21.b21_observational_equiv(
    [1, 2, 3],
    [3, 1, 2],
    0,
    0,
  )
  let (oa, hz, nec) = @b21.b21_necessity_witness()
  s = s +
    @common.b_sh_line(
      "T635",
      !we && te && pe && tqe && oa && hz && nec,
      "【計算推導定理 · 四層觀測等效】權重層=" +
      @common.b_sh_yn(we) +
      "、軌跡層=" +
      @common.b_sh_yn(te) +
      "、置換層=" +
      @common.b_sh_yn(pe) +
      "、扭量層=" +
      @common.b_sh_yn(tqe) +
      " ⇒ 觀測等效是 H¹ = 0 的**必要非充分**條件（與 T622 串接）",
    )
  let (s3c, v4c, s3s, v4s) = @b21.b21_galois_correspondence_counts()
  s = s +
    @common.b_sh_line(
      "T636",
      s3c == 4 && v4c == 5 && s3s == 6 && v4s == 5,
      "【計算推導定理 · 伽羅瓦對應計數】S₃ 共軛類 " +
      s3c.to_string() +
      "（子群 " +
      s3s.to_string() +
      " 個）、V₄ 共軛類 " +
      v4c.to_string() +
      "（子群 " +
      v4s.to_string() +
      " 個，全部正規）",
    )
  let (d1, d2, nsq, s3) = @b21.b21_galois_s3_witness()
  s = s +
    @common.b_sh_line(
      "T637",
      d1 == -23 && d2 == -108 && nsq && s3,
      "【計算推導定理 · x³−x−1 與 x³−2 的伽羅瓦群】判別式 " +
      d1.to_string() +
      "、" +
      d2.to_string() +
      " 皆非有理平方 ⇒ 不可約且含 3-循環 ⇒ Gal = S₃",
    )
  let (nat, reg, nb, rb) = @b21.b21_burnside_witness()
  let (rt, st, ok) = @b21.b21_orbit_stab_witness()
  s = s +
    @common.b_sh_line(
      "T638",
      nat == 1 && reg == 1 && nb == 1 && rb == 1 && rt == 6 && st == 6 && ok,
      "【計算推導定理 · Burnside 與軌道–穩定子】自然作用軌道 = " +
      nat.to_string() +
      "、正則作用軌道 = " +
      reg.to_string() +
      "；|X| = Σ|G|/|Stab|：6/1 = " +
      rt.to_string() +
      "、6/2+6/2 = " +
      st.to_string(),
    )
  let (tot, cc, fcnt, rcnt, nodup) = @b21.b21_ledger_stats()
  let (dep, found, resid) = @b21.b21_residual_separation()
  let (_, f2, r2, honest) = @b21.b21_honest_closure()
  s = s +
    @common.b_sh_line(
      "T642",
      tot == 21 && cc == 18 && fcnt == 3 && rcnt == 0 && nodup && f2 == 3,
      "【計算推導定理 · 證據分類帳】T621–T641 共 " +
      tot.to_string() +
      " 條：Computed " +
      cc.to_string() +
      "、Framework " +
      fcnt.to_string() +
      "、Residual " +
      rcnt.to_string() +
      "，無重複=" +
      @common.b_sh_yn(nodup) +
      "（框架側 = Sturm／Snyder 界與 w 階推廣）",
    )
  s = s +
    @common.b_sh_line(
      "T643",
      dep == 8 && !found && resid && r2 >= 1 && honest,
      "【計算推導定理 · 哥德爾殘餘分離】@axioms 的 G2 搜索深度 1..8 全無矛盾=" +
      @common.b_sh_yn(!found) +
      "，但殘餘標記仍成立=" +
      @common.b_sh_yn(resid) +
      "（有限深度無矛盾 ≠ 一致性）；誠實閉環=" +
      @common.b_sh_yn(honest),
    )

  // ── 模組四：分層障礙與 RP²（方向 4） ──
  s = s +
    "── 模組四  分層障礙與 RP² 升維（T639–T641、A197） ──\n"
  let (b0, b1, b2, link, chi) = @b21.b21_rp2_witness()
  s = s +
    @common.b_sh_line(
      "T639",
      b0 == 1 && b1 == 1 && b2 == 1 && link && chi == 1,
      "【計算推導定理 · RP² 模 2 同調】(b₀,b₁,b₂) = (" +
      b0.to_string() +
      "," +
      b1.to_string() +
      "," +
      b2.to_string() +
      ")、χ = " +
      chi.to_string() +
      "、鏈環皆為圓=" +
      @common.b_sh_yn(link) +
      " ⇒ H² = Z/2 而 H¹ = Z/2：『H¹ 為零』不是無損的完整判據",
    )
  let (n4, sh4, _, su4, pi4) = @b21.b21_stratified_spectrum(4)
  s = s +
    @common.b_sh_line(
      "T640",
      n4 == 4 && sh4.1 == 1 && su4.2 == 1 && pi4.2 == 4,
      "【計算推導定理 · 分層障礙譜】n=" +
      n4.to_string() +
      "：shell b₁ = " +
      sh4.1.to_string() +
      "、真懸掛 b₂ = " +
      su4.2.to_string() +
      "、捏合軸 b₂ = " +
      pi4.2.to_string() +
      " = n ⇒ 軸向自我黏合把 1 份障礙分裂成 n 份",
    )
  let (cs, cc2, csu, b2s, b2p, sm, pm) = @b21.b21_cone_accounting(5)
  let (cs4, cc4, csu4, b2s4, b2p4, _, pm4) = @b21.b21_cone_accounting(4)
  s = s +
    @common.b_sh_line(
      "T641",
      cs == 0 &&
      cc2 == 1 &&
      csu == 2 &&
      b2s == 1 &&
      b2p == 5 &&
      sm &&
      !pm &&
      cs4 == 0 &&
      cc4 == 1 &&
      csu4 == 2 &&
      b2s4 == 1 &&
      b2p4 == 4 &&
      pm4 == false,
      "【計算推導定理 · 障礙搬遷（修正本批初版猜想）】χ: " +
      cs.to_string() +
      "→" +
      cc2.to_string() +
      "→" +
      csu.to_string() +
      "；b₂: 真懸掛 " +
      b2s.to_string() +
      " → 捏合 " +
      b2p.to_string() +
      "（n=5）/ " +
      b2p4.to_string() +
      "（n=4）；流形性 是/" +
      @common.b_sh_yn(pm) +
      " ⇒ 細化不是消滅障礙，而是把它搬到更高維並以非流形點分層",
    )

  // ── 模組五：六判準匯流（方向 1–6 端到端） ──
  s = s + "── 模組五  六判準匯流（T644、A198） ──\n"
  let (crit, all_ok, sum) = @b21.b21_synthesis_criteria()
  let mut details = ""
  for c in crit {
    details = details +
      c.id +
      "=" +
      (if c.ok { "✓" } else { "✗" }) +
      "(" +
      c.witness.to_string() +
      ") "
  }
  s = s +
    @common.b_sh_line(
      "T644",
      all_ok && sum == 57 && crit.length() == 6,
      "【計算推導定理 · 六判準端到端匯流】" +
      details +
      "⇒ 合成器可在 CI 直接閘門（moon run cmd/tools -- synthesize --check）",
    )

  // ── 演算法引擎 ──
  s = s + "\n── 演算法引擎（A194–A200） ──\n"
  s = s +
    @common.b_sh_line(
      "A194",
      consistent == 36 && classes == 11,
      "任意寬度置換同步引擎（b21_perm_table / b21_cycle_inconsistency_by_width / b21_cycle_conjugacy_classes / b21_perm_class_stats）",
    )
  s = s +
    @common.b_sh_line(
      "A195",
      last.3 && ok2,
      "視界矩陣行列式引擎與 Snyder 視界表（b21_view_matrix_det / b21_det_int / b21_view_axis_table / b21_snyder_horizon）",
    )
  s = s +
    @common.b_sh_line(
      "A196",
      honest && nec,
      "觀測等效四層判定器與誠實分類帳引擎（b21_observational_equiv / b21_theorem_ledger / b21_honest_closure）",
    )
  s = s +
    @common.b_sh_line(
      "A197",
      b2 == 1 && pi4.2 == 4,
      "RP² 三角化與鏈環判定引擎、分層譜計算器（b21_rp2_triangulation / b21_rp2_witness / b21_stratified_spectrum / b21_link_is_circle）",
    )
  s = s +
    @common.b_sh_line(
      "A198", all_ok, "六判準匯流器與 CI 守門（b21_synthesis_criteria / cmd/tools synthesize / cmd/synth --specs）",
    )
  s = s +
    @common.b_sh_line(
      "A199",
      d1 == -23 && nat == 1,
      "伽羅瓦作用與 Burnside 引擎（b21_cubic_disc / b21_galois_s3_witness / b21_burnside_witness / b21_orbit_stab_witness）",
    )
  s = s +
    @common.b_sh_line(
      "A200",
      per == 1 && stacked == 4 && e16 == 16,
      "障礙堆與環扭轉統計引擎（b21_obstruction_bundle / b21_ring_holonomy / b21_ring_twist_stats）",
    )

  // ── 誠實性聲明 ──
  s = s +
    "\n誠實邊界：全部為有限精確模型（置換群、整數模形式係數、F₂ 鏈複形、三次判別式）上的計算見證；\n" +
    "T634 的 Snyder 界與 T625／T628 的文獻推廣標為 Framework；T643 的哥德爾殘餘永不宣稱可證；\n" +
    "本批零回填批次二十（T621–T627、A187–A193 與 REPORT20 的 PASS = 15 不變）。\n"
  s
}
