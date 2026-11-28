///|
/// batch16_wbtest.mbt — 批次十六白盒測試（含自主演算法合成與超優化：T498–T525、A106–A125，PASS = 48）。
///
/// 逐一鎖定所有整數見證、駐留反射紅分割數、OCF+CNF 全序三元組數、IIRD 單一外部 Mahlo 節點數、
/// 零洩漏預宇宙實例數、量詞階數與四座自主合成／超優化引擎精確輸出。
test "b16-mahlo-stationary-lob-and-red-reflection" {
  let fr = @b16.b16_std_frame()
  let (join_ok, mono_ok, ns_ok, lob_ok, meet_fail, flt_gap) = @b16.b16_mahlo_algebra_laws(
    fr,
  )
  assert_true(join_ok)
  assert_true(mono_ok)
  assert_true(ns_ok)
  assert_true(lob_ok)
  assert_eq(meet_fail, 110848)
  assert_eq(flt_gap, 8)
  inspect(
    @common.b_sh_arr_i32(@b14.b14_bits(@b16.b16_mahlo_op(fr, fr.reg_mask))),
    content="[4, 5, 6, 8]",
  )
  let (club_inter, red_fo, red_so, red_parts) = @b16.b16_stat_reflect_red_theorem(
    fr,
  )
  assert_true(club_inter)
  assert_true(red_fo)
  assert_true(red_so)
  assert_eq(red_parts, 6561)
}

///|
test "b16-transfinite-diagonal-catalan-and-fodor" {
  let fr = @b16.b16_std_frame()
  let (strict_ch, pops, sing_trap) = @b16.b16_transfinite_chain_check(fr)
  assert_true(strict_ch)
  assert_true(sing_trap)
  inspect(@common.b_sh_arr_i32(pops), content="[7, 4, 2, 1, 0]")
  inspect(
    @common.b_sh_arr_i32(@b16.b16_mahlo_rank_vec(fr)),
    content="[-1, 0, 0, 0, 1, 1, 2, -1, 3]",
  )
  let (diag_ok, diag_pts, strata_stat, strata_pops) = @b16.b16_diag_mahlo_check(
    fr,
  )
  assert_true(diag_ok)
  assert_true(strata_stat)
  inspect(@common.b_sh_arr_i32(diag_pts), content="[1, 4, 6, 8]")
  inspect(@common.b_sh_arr_i32(strata_pops), content="[3, 2, 1]")
  let (cat_ns, conv_ok, equiv_ok, evasion) = @b16.b16_reg_fixpoint_theorem(fr)
  assert_true(conv_ok)
  assert_true(equiv_ok)
  assert_eq(evasion, 1)
  inspect(@common.b_sh_arr_i32(cat_ns), content="[1, 2, 5, 14, 42, 132]")
  let (diag_id, checked, inacc_ok, cex_ok) = @b16.b16_fodor_theorem(fr)
  assert_true(diag_id)
  assert_eq(checked, 3720)
  assert_true(inacc_ok)
  assert_true(cex_ok)
}

///|
test "b16-mahlo-ocf-and-cantor-normal-form" {
  let (ord_ok, pool_n, triples, std_ok, fund_ok, down_steps) = @b16.b16_ocf_cnf_theorems()
  assert_true(ord_ok)
  assert_eq(pool_n, 80)
  assert_eq(triples, 512000)
  assert_true(std_ok)
  assert_true(fund_ok)
  assert_eq(down_steps, 13)
}

///|
test "b16-tt-ext-iird-single-mahlo-int-and-aut" {
  let (ext_cl, ext_el, ext_st, max1, max2) = @b16.b16_ext_mahlo_theorem()
  assert_true(ext_cl)
  assert_true(ext_el)
  assert_true(ext_st)
  assert_eq(max1, 41)
  assert_eq(max2, 231)
  let (iird_ok, specs, nodes, cata_ok, rej_bad) = @b16.b16_iird_ext_mahlo_theorem()
  assert_true(iird_ok)
  assert_eq(specs, 3)
  assert_eq(nodes, 19)
  assert_true(cata_ok)
  assert_true(rej_bad)
  let (int_ok, subs, lifted, zero_res) = @b16.b16_int_mahlo_theorem()
  assert_true(int_ok)
  assert_eq(subs, 3)
  assert_eq(lifted, 24)
  assert_true(zero_res)
  let (aut_rej, aut_wf, aut_dom, aut_tower) = @b16.b16_aut_mahlo_theorem()
  assert_true(aut_rej)
  assert_true(aut_wf)
  assert_true(aut_dom)
  inspect(@common.b_sh_arr_i32(aut_tower), content="[2, 5, 11, 23, 47, 95]")
}

///|
test "b16-explicit-math-indpt-pre-universe-and-ep-mahlo" {
  let (kl_ok, local_ok, closed_cnt) = @b16.b16_em_axiomatic_theorem()
  assert_true(kl_ok)
  assert_true(local_ok)
  assert_eq(closed_cnt, 4)
  let (frz_ok, mono_ok, sound_ok, pre_cnt) = @b16.b16_pre_universe_theorem()
  assert_true(frz_ok)
  assert_true(mono_ok)
  assert_true(sound_ok)
  assert_eq(pre_cnt, 78732)
  let (ep_conv, ep_kt, ep_part, ep_dual, m_ep, ep_szs) = @b16.b16_ep_mahlo_theorem()
  assert_true(ep_conv)
  assert_true(ep_kt)
  assert_true(ep_part)
  assert_true(ep_dual)
  assert_eq(m_ep, 127)
  inspect(@common.b_sh_arr_i32(ep_szs), content="[2, 3, 4]")
}

///|
test "b16-strictly-positive-ir-and-pi-reflecting-universe" {
  let (ir_wf, ir_rej, ir_s, ir_p, pos_ext, pos_ep) = @b16.b16_ir_mahlo_theorem()
  assert_true(ir_wf)
  assert_true(ir_rej)
  assert_eq(ir_s, 9)
  assert_eq(ir_p, 24)
  assert_true(pos_ext)
  assert_true(pos_ep)
  let (d0_abs, s1_up, p1_dn, nt_brk, hf_pairs) = @b16.b16_levy_persistence_theorem()
  assert_true(d0_abs)
  assert_true(s1_up)
  assert_true(p1_dn)
  assert_true(nt_brk)
  assert_eq(hf_pairs, 25)
  let (pi_f_ok, pi_rks, pi_tw_ok, rm2_pops, rm3_m) = @b16.b16_pi_reflect_theorem()
  assert_true(pi_f_ok)
  assert_true(pi_tw_ok)
  inspect(@common.b_sh_arr_i32(pi_rks), content="[2, 3, 4, 5, 6]")
  inspect(@common.b_sh_arr_i32(rm2_pops), content="[7, 6, 5, 4]")
  assert_eq(rm3_m, 128)
}

///|
test "b16-five-way-synthesis-and-report16-contract" {
  let fr = @b16.b16_std_frame()
  let (eq5_ok, eq5_vec) = @b16.b16_five_way_equivalence(fr)
  assert_true(eq5_ok)
  inspect(@common.b_sh_bools(eq5_vec), content="{0, 0, 0, 0, 1, 1, 1, 0, 1}")
  let (land_ok, profiles) = @b16.b16_universe_landscape()
  assert_true(land_ok)
  assert_eq(profiles.length(), 10)
  let (zfc_fin, ga2_ok, g2_ok) = @b16.b16_honesty_closure_check()
  assert_true(zfc_fin)
  assert_true(ga2_ok)
  assert_true(g2_ok)
  let r = report16()
  assert_eq(b_sh_count_sub(r, "[FAIL]"), 0)
  assert_eq(b_sh_count_sub(r, "[PASS]"), 48)
  assert_true(@common.b_sh_contains(r, "PASS = 48"))
}

///|
test "b16-autonomous-synthesis-and-superoptimization-engines" {
  let (cegis_ok, cegis_rds, cegis_evals, cegis_kept, fast_ok) = @b16.b16_cegis_stat_theorem()
  assert_true(cegis_ok)
  assert_true(fast_ok)
  assert_true(cegis_rds >= 2 && cegis_rds <= 8)
  assert_true(cegis_evals > cegis_kept && cegis_kept > 0)
  let (ocf_syn_ok, f_aut, f_split, f_cat, ocf_cls) = @b16.b16_ocf_guided_synth_theorem()
  assert_true(ocf_syn_ok)
  assert_eq(f_aut, "((3 * 2^(k)) - 1)")
  assert_true(@common.b_sh_contains(f_split, "3^(k)"))
  assert_true(@common.b_sh_contains(f_cat, "(k + 2)"))
  assert_true(ocf_cls > 100)
  let (fa_ok, dp9, dp12, dp24, w24) = @b16.b16_frontier_automaton_theorem()
  assert_true(fa_ok)
  assert_eq(dp9, 110848L)
  assert_eq(dp12, 9890048L)
  assert_eq(dp24, 247360012607488L)
  assert_eq(w24, 3)
  let (iird_ok, tested, scc_cnt, peak_v, saved_nd) = @b16.b16_synth_optimal_iird(
    2, 24,
  )
  assert_true(iird_ok)
  assert_eq(tested, 24)
  assert_eq(scc_cnt, 24)
  assert_true(peak_v > 100)
  assert_true(saved_nd > 0L)
}
