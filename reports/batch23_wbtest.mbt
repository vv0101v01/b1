///|
/// batch23_wbtest.mbt — 批次二十三白盒單元測試（覆蓋 T665–T679、A211–A218 與負見證 N23-1..N23-5）。

///|
test "b23_tucker_mera_and_stiefel" {
  let (ttn_eq, r64, r15b) = @b23.b23_ttn_expansion_and_compression_theorem()
  assert_true(ttn_eq)
  assert_eq(r64, 128L)
  assert_true(r15b >= 10922L)

  let (g_inv, l_inv, tw_chg) = @b23.b23_bond_gauge_and_loop_holonomy_theorem()
  assert_true(g_inv)
  assert_true(l_inv)
  assert_true(tw_chg)

  let (iso_ok, sig_ok, nz_ok, bad_iso) = @b23.b23_mera_isometric_denoising_theorem()
  assert_true(iso_ok && sig_ok && nz_ok && bad_iso)

  let (st_ok, br_ok, nrm_ok) = @b23.b23_heterogeneous_stiefel_bridge_theorem()
  assert_true(st_ok && br_ok && nrm_ok)
}

///|
test "b23_wreath_rope_and_monomial_fold" {
  let (w_ord, w_red, s4_v, pred_eq) = @b23.b23_gqa_wreath_symmetry_theorem()
  assert_eq(w_ord, 1036800L)
  assert_eq(w_red, 462L)
  assert_eq(s4_v, 8)
  assert_true(pred_eq)

  let (ro_ok, blk_ok, bad_pair) = @b23.b23_rope_symplectic_block_theorem()
  assert_true(ro_ok && blk_ok && bad_pair)

  let (fold_eq, z_ops) = @b23.b23_monomial_layer_zero_cost_fold_theorem()
  assert_true(fold_eq && z_ops)

  let (hol_nt, w_kept, fix6) = @b23.b23_triad_wreath_cone_alignment_theorem()
  assert_true(hol_nt && w_kept)
  assert_eq(fix6, 6)
}

///|
test "b23_dast_three_stage_and_benchmark" {
  let (s1_ok, rsz, csz, rej_ok) = @b23.b23_stage1_syntactic_scrub_theorem()
  assert_true(s1_ok && rsz > csz && rej_ok)

  let (raw_hit, b4_both, ood4) = @b23.b23_stage2_b4_hole_cegis_theorem()
  assert_true(!raw_hit && b4_both)
  assert_eq(ood4, 4)

  let (eg_eq, bl_c, op_c) = @b23.b23_stage3_egraph_ocf_canonical_theorem()
  assert_true(eg_eq && op_c < bl_c)

  let (sem_eq, r_tot, c_tot) = @b23.b23_kernel_search_compression_theorem()
  assert_true(sem_eq && r_tot >= c_tot * 2)

  let (sh, nh, dh, tot) = @b23.b23_small_lm_triad_benchmark_theorem()
  assert_eq(tot, 60)
  assert_true(sh < nh && nh < dh && dh >= 48 && dh <= 56)

  let (r0, r1, leaks) = @b23.b23_self_distillation_loop_theorem()
  assert_true(r1 > r0 && leaks == 0)

  let (br_ok, cp_ok, g2_res, th1) = @b23.b23_honest_g2_residual_ledger_theorem()
  assert_true(br_ok && cp_ok)
  assert_eq(g2_res, 1)
  assert_eq(th1, 1)
}

///|
test "b23_exact_rat_tir_bridge" {
  match @b23.b23_eval_exact_rat_expr("comb(12, 4) * 3^2 - 45") {
    Some(r) => assert_eq(r.to_string(), "4410")
    None => assert_true(false)
  }
  match @b23.b23_eval_exact_rat_expr("(1/3 + 1/4) / (7/12)") {
    Some(r) => assert_eq(r.to_string(), "1")
    None => assert_true(false)
  }
  match @b23.b23_eval_exact_rat_expr("powmod(7, 2026, 1000) + gcd(84, 126)") {
    Some(r) => assert_eq(r.to_string(), "691")
    None => assert_true(false)
  }
  let j = @b23.b23_run_tsv_exact_eval("q1\tbad_syntax|(5/6 - 1/8)\n")
  assert_true(j.contains("17/24"))
}
