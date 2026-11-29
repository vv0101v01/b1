///|
/// batch19_wbtest.mbt — 批次十九七大結構白盒測試套件（逐一驗證 T586–T620 與 A166–A186 核心不變量與反例）。

///|
test "b19_mod1_mahlo_functorial_refl" {
  // 驗證 p=2, k=2, a_2=-2 上 Sym^3 (GL_2 -> GL_4) 之迴文自互反律：q = 2, exp(j=1) = 6 - 3 = 3 => e_3 == 8 * e_1
  let e3 = @b19.b19_sym_power_satake(-2L, 2, 2, 3)
  assert_eq(e3.length(), 5)
  assert_eq(e3[0], 1L)
  assert_eq(e3[4], 64L)
  assert_eq(e3[3], 8L * e3[1])
  let (sym_ok, rs_ok, pleth_ok, checked) = @b19.b19_sym_and_plethysm_functorial_theorem()
  assert_true(sym_ok)
  assert_true(rs_ok)
  assert_true(pleth_ok)
  assert_true(checked >= 24)
  let (m_ok, non_m_ok, iter_ok, sing_ok, wits) = @b19.b19_mahlo_functorial_reflection_theorem()
  assert_true(m_ok && non_m_ok && iter_ok && sing_ok)
  assert_true(wits.length() >= 4)
}

///|
test "b19_mod2_automorphic_quotient_smallness" {
  // q=2 時全局極限質量 1 / ((2-1)^2 * (4-1)) = 1/3；d=0, bound=0 (僅半穩定 GL_2(F_2), 階 6) 質量 = 1/6
  assert_eq(@b19.b19_tamagawa_global_mass_rat(2), @core.Rat::make(1L, 3L))
  assert_eq(@b19.b19_hn_truncated_mass_rat(0, 0, 2), @core.Rat::make(1L, 6L))
  assert_eq(
    @b19.b19_hn_truncated_mass_rat(0, 4, 3),
    @b19.b19_hn_closed_mass_rat(0, 4, 3),
  )
  assert_eq(
    @b19.b19_hn_truncated_mass_rat(1, 5, 3),
    @b19.b19_hn_closed_mass_rat(1, 5, 3),
  )
  let (t1, t2, t3, t4, t5, unres, m_str) = @b19.b19_automorphic_quotient_smallness_theorem()
  assert_true(t1 && t2 && t3 && t4 && t5)
  assert_eq(unres, 278691840L)
  assert_eq(m_str, "1/3")
}

///|
test "b19_mod3_multi_universe_langlands_web" {
  let (t1, t2, t3, t4, t5, tr_len, stages) = @b19.b19_multi_universe_langlands_web_theorem()
  assert_true(t1 && t2 && t3 && t4 && t5)
  assert_true(tr_len >= 20)
  assert_eq(stages, [2, 4, 8, 16])
}

///|
test "b19_mod4_dual_categorical_refl" {
  assert_eq(@b19.b19_dual_isogeny_lpacket_size(6, 3), 3)
  assert_eq(@b19.b19_dual_isogeny_lpacket_size(12, 4), 4)
  let (t1, t2, t3, t4, t5, checks, fails) = @b19.b19_dual_categorical_reflection_theorem()
  assert_true(t1 && t2 && t3 && t4 && t5)
  assert_true(checks >= 1000)
  assert_eq(fails, 2)
}

///|
test "b19_mod5_refl_duality_bidir" {
  let (_, _, id_ok) = @b19.b19_satake_hecke_bidir_matrices(5L, 6)
  assert_true(id_ok)
  let (t1, t2, t3, t4, t5, subs, concepts) = @b19.b19_refl_duality_bidirectional_theorem()
  assert_true(t1 && t2 && t3 && t4 && t5)
  assert_eq(subs, 10)
  assert_eq(concepts, 6)
}

///|
test "b19_mod6_local_to_global_refl" {
  let (b, pen, col, c1, c2) = @b19.b19_sturm_reflection_horizon_audit(30)
  assert_eq(b, 2)
  assert_true(pen && col)
  assert_eq(c1, 696L)
  assert_eq(c2, -1032L)
  let (t1, t2, t3, t4, t5, slen, obs) = @b19.b19_local_to_global_penetration_theorem()
  assert_true(t1 && t2 && t3 && t4 && t5)
  assert_eq(slen, 60)
  assert_eq(obs, 4)
}

///|
test "b19_mod7_internal_mahlo_objectification" {
  let (t1, t2, t3, t4, rt, wits) = @b19.b19_seven_structure_master_theorem()
  assert_true(t1 && t2 && t3 && t4)
  assert_eq(rt, 6)
  assert_eq(wits, [16, 10, 6, 60, 6])
  let (con_ok, hon_ok, chk, res) = @b19.b19_langlands_mahlo_honest_closure()
  assert_true(con_ok && hon_ok)
  assert_eq(chk, 2)
  assert_eq(res, 1)
}
