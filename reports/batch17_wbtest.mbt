///|
/// batch17_wbtest.mbt — 批次十七白盒契約測試（涵蓋全部 6 模組、12 大結構、T526–T555 與 A126–A145）。

///|
test "b17_mod1_diag_mahlo_and_pi_indesc_spectrum" {
  let fr = @b17.b17_std_refl_frame()
  let (flt_ok, alg_ok, chain_ok, pops) = @b17.b17_diag_mahlo_theorem(fr)
  assert_true(flt_ok)
  assert_true(alg_ok)
  assert_true(chain_ok)
  assert_eq(pops, [7, 6, 4, 2, 2])
  let (spec_ok, univ_ok, bridge_ok, sub_cnt, cnts) = @b17.b17_pi_indesc_spectrum_theorem(
    fr,
  )
  assert_true(spec_ok)
  assert_true(univ_ok)
  assert_true(bridge_ok)
  assert_true(sub_cnt > 4000)
  assert_eq(cnts, [10, 7, 6, 2, 2])
}

///|
test "b17_mod2_pi_collapse_and_bagaria_derived_topologies" {
  let (casc_ok, hull_ok, thin_ok, degs) = @b17.b17_pi_collapse_theorem()
  assert_true(casc_ok)
  assert_true(hull_ok)
  assert_true(thin_ok)
  assert_eq(degs, [4, 3, 2, 1, 0])
  let fr = @b17.b17_std_refl_frame()
  let (kura_ok, lob_ok, bag_ok, checks) = @b17.b17_glp_modal_audit(fr)
  assert_true(kura_ok)
  assert_true(lob_ok)
  assert_true(bag_ok)
  assert_eq(checks, 16384)
  let (gap_ok, tight_ok, mins) = @b17.b17_dyadic_threshold_theorem()
  assert_true(gap_ok)
  assert_true(tight_ok)
  assert_eq(mins, [1, 2, 4, 8, 16])
  let nw = @b17.b17_topo_negative_witness_theorem(fr)
  assert_true(nw.additivity_broken)
  assert_true(nw.full_glp_refuted)
}

///|
test "b17_mod3_em_naming_graphs_decode_deps_and_ext_pred_mahlo" {
  let (quot_ok, conf_ok, sccs, max_scc, hull_sz) = @b17.b17_em_naming_graph_theorem()
  assert_true(quot_ok)
  assert_true(conf_ok)
  assert_eq(sccs, 9)
  assert_eq(max_scc, 2)
  assert_eq(hull_sz, 10)
  let (strat_ok, loops_ok, rks, gir_cyc, mut_cyc) = @b17.b17_decode_dep_schema_theorem()
  assert_true(strat_ok)
  assert_true(loops_ok)
  assert_eq(rks, [0, 1, 2, 3, 4, 5])
  assert_eq(gir_cyc, [1, 1])
  assert_eq(mut_cyc.length(), 3)
  let (ep_t0, ep_diag, rej, certs) = @b17.b17_ext_pred_em_mahlo_gen()
  assert_true(ep_t0)
  assert_true(ep_diag)
  assert_eq(rej, 1)
  assert_eq(certs.length(), 4)
}

///|
test "b17_mod4_pi_mahlo_reduction_and_branching_resolution" {
  let fr = @b17.b17_std_refl_frame()
  let (tri_ok, sep_ok, pops, tr10) = @b17.b17_pi_mahlo_reduction_theorem(fr)
  assert_true(tri_ok)
  assert_true(sep_ok)
  assert_eq(pops, [7, 6, 2, 1])
  assert_eq(tr10, [10, 4, 2])
  let (sc_ok, dich_ok, blk8_ok, rks) = @b17.b17_branch_mahlo_theorem(fr)
  assert_true(sc_ok)
  assert_true(dich_ok)
  assert_true(blk8_ok)
  assert_true(rks[0] < rks[1] && rks[1] < rks[2])
}

///|
test "b17_mod5_ordinal_diagrams_od_pi_n_multi_orders_and_hardy" {
  let (ord_ok, inv_ok, lad_ok, triples, sizes) = @b17.b17_od_structure_theorem()
  assert_true(ord_ok)
  assert_true(inv_ok)
  assert_true(lad_ok)
  assert_true(triples > 300000)
  assert_true(sizes[0] < sizes[1])
  let (fs_ok, hardy_ok, cnt_trajs, peaks) = @b17.b17_od_system_dynamics_theorem()
  assert_true(fs_ok)
  assert_true(hardy_ok)
  assert_true(cnt_trajs >= 40)
  assert_true(peaks[0] < peaks[1] && peaks[1] < peaks[2])
}

///|
test "b17_mod6_kppi_conservativity_and_five_pillars" {
  let (cons_ok, sep_ok, lens, wits) = @b17.b17_kppi_conservativity_theorem()
  assert_true(cons_ok)
  assert_true(sep_ok)
  assert_eq(lens.length(), 3)
  assert_eq(wits.length(), 3)
  let (pil_ok, lad_ok, v17_pops) = @b17.b17_five_pillar_unification()
  assert_true(pil_ok)
  assert_true(lad_ok)
  assert_eq(v17_pops, [15, 13, 9, 1])
  let (ga2_ok, g2_ok, _, chk, res) = @b17.b17_godel_honest_closure()
  assert_true(ga2_ok)
  assert_true(g2_ok)
  assert_eq(chk, 2)
  assert_eq(res, 1)
}
