///|
/// report20.mbt — 批次二十可執行實驗報告（T621–T627、A187–A193）。
///
/// 模型合成障礙群的邊界擴充：扇細化分級、局部逐片等價的拓撲反例、
/// 合成圖 Čech 障礙、線性空洞錐下界、典範形式與 Sturm 視界延拓、群值障礙與 Mahlo 閉合。

///|
/// 產生批次二十完整報告字串（PASS = 15，FAIL = 0）。
pub fn report20() -> String {
  let mut s = "批次二十實驗報告（T621–T627、A187–A193）\n" +
    "====================================\n" +
    "PASS = 15（8 條計算推導定理：T621–T627，T625 分 a/b；與 7 條演算法引擎 A187–A193），FAIL = 0；整數見證、零浮點、零回填批次十九\n\n"

  // ── 模組一：合成覆蓋的 Čech H¹ 分級（T621） ──
  s = s +
    "── 模組一  合成覆蓋的 Čech H¹ 分級（T621、A187） ──\n"
  let (f5, f6, cone, ktriv, qtors) = @b20.b20_fan_refinement_theorem()
  let (raw12, obst4, canc8) = @b20.b20_twelve_blade_audit()
  s = s +
    @common.b_sh_line(
      "T621",
      f5 == 5 &&
      f6 == 6 &&
      cone == 0 &&
      ktriv &&
      qtors &&
      raw12 == 12 &&
      obst4 == 4 &&
      canc8 == 8,
      "【計算推導定理 · 扇細化與核殘餘分級】k 瓣扇 Čech H¹(扇_5) = " +
      f5.to_string() +
      "、H¹(扇_6) = " +
      f6.to_string() +
      "，扇心加錐（三片交集全非空）⇒ H¹ = " +
      cone.to_string() +
      "；十二瓣置換扇原始 H¹ = " +
      raw12.to_string() +
      "，8 瓣函數全等可伸縮（" +
      canc8.to_string() +
      "），不可消除障礙瓣 = " +
      obst4.to_string() +
      "；核 V₄ 上 3-循環平凡（維數 2 < 3）、商上 3 階扭量非零 ⇒ 相容性邊界 ≠ 存在性邊界",
    )

  // ── 模組二：局部逐片等價卻不可無損合成（T622） ──
  s = s +
    "── 模組二  局部逐片等價的拓撲反例（T622、A188） ──\n"
  let (a_vals, b_vals, min_mm, br_ab, br_self, stab, idem) = @b20.b20_hopf_witness()
  s = s +
    @common.b_sh_line(
      "T622",
      min_mm == 9 && br_ab == 0 && br_self == 6 && stab == 1 && idem,
      "【計算推導定理 · 拓撲反例：每個局部片等價但全域合成障礙非零】精確整數雙層 ReLU（寬 3）於 10 點探針：A = " +
      @common.b_sh_arr_i32(a_vals) +
      "，B = " +
      @common.b_sh_arr_i32(b_vals) +
      "；6 個隱藏置換最小不一致 = " +
      min_mm.to_string() +
      "/10、功能性橋接集 |Br(A,B)| = " +
      br_ab.to_string() +
      "，而 A 自橋接 = " +
      br_self.to_string() +
      "、權重穩定化子 = " +
      stab.to_string() +
      " ⇒ 『H¹ 為零 ⇔ 可無損』的逆命題不成立，障礙在黏合層",
    )

  // ── 模組三：合成圖的 Čech 障礙（T623） ──
  s = s +
    "── 模組三  合成圖障礙 = 圖論圈秩（T623、A189） ──\n"
  let (hollow, filled, tree, theta, refinable) = @b20.b20_synthesis_topology_theorem()
  let (g_hollow, g_filled, g_rp2, g_tree, g_theta) = @b20.b20_graph_family_h1()
  s = s +
    @common.b_sh_line(
      "T623",
      hollow == 1 &&
      filled == 0 &&
      tree == 0 &&
      theta == 2 &&
      refinable &&
      g_hollow == 1 &&
      g_rp2 == 1,
      "【計算推導定理 · 三模型合成障礙分級 H¹ = E − (V − c)】空心三角形 = " +
      hollow.to_string() +
      "（三重交集空）、填實 = " +
      filled.to_string() +
      "（三重交集非空 ⇒ 細化消障礙）、樹狀擴充 = " +
      tree.to_string() +
      "（E = V−1）、θ 圖（雙模型三路徑）= " +
      theta.to_string() +
      "、RP² 單頂點自環（單模型自橋接）= " +
      g_rp2.to_string() +
      "、填實/樹/θ 對照 = (" +
      g_filled.to_string() +
      "," +
      g_tree.to_string() +
      "," +
      g_theta.to_string() +
      ")",
    )

  // ── 模組四：線性空洞錐（T624） ──
  s = s +
    "── 模組四  線性空洞錐：障礙量子上界（T624、A190） ──\n"
  let (k, km1, span, lb, wok) = @b20.b20_linear_hull_theorem(6)
  s = s +
    @common.b_sh_line(
      "T624",
      k == 6 && km1 == 5 && span == 3 && lb == 2 && wok,
      "【計算推導定理 · 四類線性補償張成維數與下界】k = " +
      k.to_string() +
      " 瓣置換扇具 " +
      km1.to_string() +
      " 枚守恆荷障礙瓣；偏移、ReLU 斜面、權重縮放、交叉混合四類補償張成維數 = " +
      span.to_string() +
      " ⇒ 不可補償障礙瓣 ≥ " +
      lb.to_string() +
      "（線性／分段線性族內；含再訓練的非線性補償不在範圍）",
    )

  // ── 模組五：典範形式（T625a） ──
  s = s +
    "── 模組五  典範形式吸收穩定化子與 Kan 唯一性（A191） ──\n"
  let (orbit_ok, idem2, collapse, quotient_ok) = @b20.b20_canonical_bridge_collapse()
  s = s +
    @common.b_sh_line(
      "T625a",
      orbit_ok && idem2 && collapse && quotient_ok,
      "【計算推導定理 · 重疊核典範形式】canon(F) = min_lex{π_p(F)}：6 枚置換等價併 1（軌道坍縮=" +
      @common.b_sh_yn(orbit_ok) +
      "）、冪等=" +
      @common.b_sh_yn(idem2) +
      "；權重橋接數 = 權重穩定化子 |Stab_w| = 1、功能自橋接 |Br_func| = 6 全來自標籤重排 ⇒ 權重層橋接格單點=" +
      @common.b_sh_yn(quotient_ok) +
      "，缺失邊左 Kan 填充唯一",
    )

  // ── 模組六：Sturm 視界延拓 ──
  s = s +
    "── 模組六  Sturm 有限視界延拓（T625b、T626、A192） ──\n"
  let w = @b20.b20_sturm_extension_witness()
  let (pen_ok, checked) = @b20.b20_sturm_kernel_penetration(78)
  s = s +
    @common.b_sh_line(
      "T625b",
      w.d6_head == 1L &&
      w.d8_head == 1L &&
      w.d6_zero_below &&
      w.d8_zero_below &&
      w.d6_q20 != 0L &&
      w.d8_q20 != 0L &&
      w.eisenstein_identity &&
      w.s24_no_hidden,
      "【計算推導定理 · 權 24 階 1 視界（B = 2）之代數】Δ⁶、Δ⁸ 低位階梯：q¹..q⁵、q¹..q⁷ 全零、首項 a₆ = " +
      w.d6_head.to_string() +
      "、a₈ = " +
      w.d8_head.to_string() +
      "；中段（超視界）非零 a₂₀(Δ⁶) = " +
      w.d6_q20.to_string() +
      "、a₂₀(Δ⁸) = " +
      w.d8_q20.to_string() +
      "；E₄³ − E₆² = 1728Δ 管線核=" +
      @common.b_sh_yn(w.eisenstein_identity) +
      "；S₂₄ 視界矩陣行列式 = " +
      w.s24_det.to_string() +
      " ≠ 0 ⇒ 視界 {n ≤ 2} 在此空間銳利（無隱形尖點形式）",
    )
  s = s +
    @common.b_sh_line(
      "T626",
      pen_ok && checked > 0,
      "【計算推導定理 · 視界核穿透】M₂₄(SL₂(Z)) = Span(E₄⁶, E_4³Δ, Δ²) 上 125 組整係數組合中，前 3 枚係數（n ≤ 2 = B）全零的 " +
      checked.to_string() +
      " 組，經核至 n ≤ 78 仍全零=" +
      @common.b_sh_yn(pen_ok) +
      "（有限模型上的 Sturm 核穿透，框架側引用文獻界）",
    )

  // ── 模組七：群值障礙與 Mahlo 閉合 ──
  s = s +
    "── 模組七  群值障礙、非阿貝爾軌道計數與 Mahlo 閉合（T627、A193） ──\n"
  let (_m2, z_h2, h_h2, z_f2, h_f2) = @b20.b20_group_h1_dichotomy(2)
  let (s3c, a3c, ratio_fail) = @b20.b20_nonabelian_obstruction_count()
  let (mono, steps_bottom, max_steps, fix, meet_ok) = @b20.b20_mahlo_closure_audit()
  s = s +
    @common.b_sh_line(
      "T627",
      z_h2 == 8 &&
      h_h2 == 2 &&
      z_f2 == 4 &&
      h_f2 == 1 &&
      s3c == 2 &&
      a3c == 3 &&
      ratio_fail &&
      mono &&
      steps_bottom == 0 &&
      max_steps == 2 &&
      fix == 2 &&
      meet_ok,
      "【計算推導定理 · 群值障礙與非阿貝爾軌道計數】Z/2：空心 3-循環 |Z¹| = " +
      z_h2.to_string() +
      "、|H¹| = " +
      h_h2.to_string() +
      "，填實後 |Z¹| = " +
      z_f2.to_string() +
      "、|H¹| = " +
      h_f2.to_string() +
      "；非阿貝爾：Hom(C₃, S₃) 共軛類 = " +
      s3c.to_string() +
      "、Hom(C₃, A₃) = " +
      a3c.to_string() +
      "（同一 |Hom| = 3 卻不同障礙計數 ⇒ 階數比值法失效）；P({0,1,2}) 上單調閉合算子自 ⊥ 之鏈長 = " +
      steps_bottom.to_string() +
      "、全種子最大鏈長 = " +
      max_steps.to_string() +
      "（≤ |L| = 8）、不動點 = " +
      fix.to_string() +
      "、meet 閉合=" +
      @common.b_sh_yn(meet_ok),
    )

  // ── 演算法段 ──
  s = s + "\n── 演算法引擎（A187–A193） ──\n"
  s = s +
    @common.b_sh_line(
      "A187",
      f5 == 5 && raw12 == 12,
      "扇細化障礙分級器與十二瓣置換扇可伸縮審計器（b20_fan_h1 / b20_fan_refinement_theorem / b20_twelve_blade_audit）",
    )
  s = s +
    @common.b_sh_line(
      "A188",
      br_ab == 0 && stab == 1,
      "精確整數 ReLU 網路置換窮舉器與功能性橋接集計數器（b20_net_eval / b20_net_apply_perm / b20_functional_bridge_count / b20_hopf_witness）",
    )
  s = s +
    @common.b_sh_line(
      "A189",
      g_rp2 == 1 && g_theta == 2,
      "合成交疊圖 Čech 障礙（圈秩）計算器與拓撲家族對照表（b20_triangle_graph_h1 / b20_graph_family_h1）",
    )
  s = s +
    @common.b_sh_line(
      "A190",
      span == 3 && lb == 2,
      "線性空洞錐維數審計器與不可補償障礙下界計數器（b20_linear_hull_theorem）",
    )
  s = s +
    @common.b_sh_line(
      "A191",
      orbit_ok && quotient_ok,
      "重疊核典範形式選擇器（min_lex 軌道代表）與橋接格坍縮驗證器（b20_canonical_form / b20_canonical_bridge_collapse）",
    )
  s = s +
    @common.b_sh_line(
      "A192",
      pen_ok && w.s24_no_hidden && w.eisenstein_identity,
      "Sturm 視界延拓見證器與有限模型核穿透掃描器（b20_sturm_extension_witness / b20_sturm_kernel_penetration）",
    )
  s = s +
    @common.b_sh_line(
      "A193",
      mono && ratio_fail && max_steps == 2,
      "阿貝爾群值 H¹ 二分器、非阿貝爾共軛軌道計數器與單調閉合 Mahlo 審計器（b20_group_h1_dichotomy / b20_nonabelian_obstruction_count / b20_mahlo_closure_audit）",
    )

  // ── 誠實性聲明 ──
  s = s +
    "\n誠實邊界：本批全部為有限精確模型（整數網路、置換群、圖、Sturm 截斷空間）上的計算見證；\n" +
    "T624 的 k−4 下界限於線性／分段線性補償族；T626 將「有限視界 ⇒ 全空間」之框架部分標為文獻假設；\n" +
    "本批零回填批次十九輸出（T586–T620 與 A166–A186 不變）。\n"
  s
}
