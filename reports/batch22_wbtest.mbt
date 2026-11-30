///|
/// batch22_wbtest.mbt — 批次二十二白盒測試（十二拼圖相變—湧現智能體社會）。
///
/// 覆蓋模組一至模組六全部核心定理（T645–T664）、演算法引擎（A201–A210）與六組負見證（N22-1..N22-6）。
test "b22-sheaf-hodge-and-cone-surgery" {
  let (ortho_ok, tree_tail_zero, h_num, h_den, after_zero, phase_ok) = @b22.b22_hodge_vortex_surgery_theorem()
  inspect(ortho_ok, content="true")
  inspect(tree_tail_zero, content="true")
  inspect(h_num, content="3")
  inspect(h_den, content="1")
  inspect(after_zero, content="true")
  inspect(phase_ok, content="true")
}

///|
test "b22-general-graph-sync-and-link-blowup" {
  let (all_match, s_tree, s_dia, tot_dia, s_disc) = @b22.b22_general_graph_sync_law_theorem()
  inspect(all_match, content="true")
  inspect(s_tree, content="216")
  inspect(s_dia, content="216")
  inspect(tot_dia, content="7776")
  inspect(s_disc, content="216")
  let (mf_ok, w_b0, p_pole, p_eq, rep_b2, rep_mf) = @b22.b22_stratified_link_and_blowup_theorem()
  inspect(mf_ok, content="true")
  inspect(w_b0, content="2")
  inspect(p_pole, content="5")
  inspect(p_eq, content="2")
  inspect(rep_b2, content="1")
  inspect(rep_mf, content="true")
}

///|
test "b22-game-hodge-red-queen-and-tax" {
  let (gh_c, gh_p, gh_hn, gh_hl, gh_pyth) = @b22.b22_game_hodge_orthogonality_theorem()
  inspect(gh_c, content="true")
  inspect(gh_p, content="true")
  inspect(gh_hn, content="0")
  inspect(gh_hl, content="4")
  inspect(gh_pyth, content="true")
  let (rq_sub, rq_sup, rq_cn, rq_cd, rq_mono) = @b22.b22_red_queen_phase_transition_theorem()
  inspect(rq_sub, content="true")
  inspect(rq_sup, content="true")
  inspect(rq_cn, content="1")
  inspect(rq_cd, content="3")
  inspect(rq_mono, content="true")
  let (tx_bef, tx_zero, tx_conv, tx_nash, tx_loop) = @b22.b22_cohomological_tax_alignment_theorem()
  inspect(tx_bef, content="true")
  inspect(tx_zero, content="true")
  inspect(tx_conv, content="true")
  inspect(tx_nash, content="1")
  inspect(tx_loop, content="true")
}

///|
test "b22-active-epistemic-percolation-and-b4" {
  let (pas_amb, act_steps, act_ok, ood_ok) = @b22.b22_active_inference_sturm_theorem()
  inspect(pas_amb, content="25")
  assert_true(act_steps <= 3)
  inspect(act_ok, content="true")
  inspect(ood_ok, content="true")
  let (iso_amb, sub_amb, sup_sec, syn_gain, p_ood) = @b22.b22_epistemic_percolation_phase_theorem()
  inspect(iso_amb, content="1155")
  inspect(sub_amb, content="385")
  inspect(sup_sec, content="1")
  inspect(syn_gain, content="1155")
  inspect(p_ood, content="true")
  let (b4_both, f1_ok, f2_ok, f3_flip) = @b22.b22_b4_byzantine_consensus_phase_theorem()
  inspect(b4_both, content="true")
  inspect(f1_ok, content="true")
  inspect(f2_ok, content="true")
  inspect(f3_flip, content="true")
}

///|
test "b22-rg-soc-and-critical-slowing-slaving" {
  let (fp_ok, sn, sd, lo_ok, hi_ok) = @b22.b22_rg_renormalization_flow_theorem()
  inspect(fp_ok, content="true")
  inspect(sn, content="3")
  inspect(sd, content="2")
  inspect(lo_ok, content="true")
  inspect(hi_ok, content="true")
  let (frz, sat, cold_ok, hot_ok, av) = @b22.b22_soc_edge_of_chaos_theorem()
  inspect(frz, content="1")
  inspect(sat, content="12")
  inspect(cold_ok, content="true")
  inspect(hot_ok, content="true")
  assert_true(av >= 4 && av <= 8)
  let (s_ok, _, _, _, _, drop_ok) = @b22.b22_critical_slowing_slaving_rat_theorem()
  inspect(s_ok, content="true")
  inspect(drop_ok, content="true")
}

///|
test "b22-egraph-grokking-and-poly-width10-sync" {
  let (eg_col, raw_c, opt_c, eq_ok) = @b22.b22_egraph_ocf_collapse_theorem()
  inspect(eg_col, content="true")
  inspect(raw_c, content="11")
  assert_true(opt_c <= 6)
  inspect(eq_ok, content="true")
  let (sub_tr, sub_ood, sup_om, sup_ood) = @b22.b22_symbolic_grokking_phase_theorem()
  inspect(sub_tr, content="true")
  inspect(sub_ood, content="0")
  inspect(sup_om, content="true")
  inspect(sup_ood, content="8")
  let (w, un_mm, al_mm, ns_ok) = @b22.b22_poly_width10_sync_theorem()
  inspect(w, content="10")
  assert_true(un_mm > 0)
  inspect(al_mm, content="0")
  inspect(ns_ok, content="true")
}

///|
test "b22-map-elites-mahlo-society-and-closure" {
  let (gr_err, qd_err, niches, qd_ok) = @b22.b22_map_elites_stepping_stone_theorem()
  assert_true(gr_err > 0)
  inspect(qd_err, content="0")
  assert_true(niches >= 4)
  inspect(qd_ok, content="true")
  let (rt_ok, _, climb_ok, open_ok, rebel_blk) = @b22.b22_mahlo_society_self_objectification_theorem()
  inspect(rt_ok, content="true")
  inspect(climb_ok, content="true")
  inspect(open_ok, content="true")
  inspect(rebel_blk, content="true")
  let (u_all, u_cnt, _) = @b22.b22_twelve_puzzle_master_unification()
  inspect(u_all, content="true")
  inspect(u_cnt, content="8")
  let (l_tot, l_c, l_f, l_r, l_neg) = @b22.b22_evidence_and_neg_witness_ledger()
  inspect(l_tot, content="20")
  inspect(l_c, content="17")
  inspect(l_f, content="2")
  inspect(l_r, content="1")
  inspect(l_neg, content="true")
  let (ax1, ax2, ax3, ax4) = @b22.b22_godel_honest_emergent_closure_theorem()
  inspect(ax1, content="true")
  inspect(ax2, content="true")
  inspect(ax3, content="true")
  inspect(ax4, content="true")
}
