///|
/// batch20_wbtest.mbt — 批次二十白盒測試（模型合成障礙群的邊界擴充）。
///
/// 每個定理族至少一個測試；數值全部來自 `report20` 的實跑輸出。
test "b20-fan-refinement" {
  let (f5, f6, cone, ktriv, qtors) = @b20.b20_fan_refinement_theorem()
  inspect(f5, content="5")
  inspect(f6, content="6")
  inspect(cone, content="0")
  inspect(ktriv, content="true")
  inspect(qtors, content="true")
}

///|
test "b20-twelve-blade" {
  let (raw, obst, canc) = @b20.b20_twelve_blade_audit()
  inspect(raw, content="12")
  inspect(obst, content="4")
  inspect(canc, content="8")
}

///|
test "b20-topology-grading" {
  let (hollow, filled, tree, theta, refinable) = @b20.b20_synthesis_topology_theorem()
  inspect(hollow, content="1")
  inspect(filled, content="0")
  inspect(tree, content="0")
  inspect(theta, content="2")
  inspect(refinable, content="true")
  let (g1, g2, g3, g4, g5) = @b20.b20_graph_family_h1()
  inspect(g1, content="1")
  inspect(g2, content="0")
  inspect(g3, content="1")
  inspect(g4, content="0")
  inspect(g5, content="2")
}

///|
test "b20-linear-hull" {
  let (k, km1, span, lb, wok) = @b20.b20_linear_hull_theorem(6)
  inspect(k, content="6")
  inspect(km1, content="5")
  inspect(span, content="3")
  inspect(lb, content="2")
  inspect(wok, content="true")
}

///|
test "b20-hopf-witness" {
  let (a_vals, b_vals, min_mm, br_ab, br_self, stab, idem) = @b20.b20_hopf_witness()
  inspect(a_vals == [3, 9, 2, 9, 14, -3, 19, 12, 14, -5], content="true")
  inspect(b_vals == [3, 3, 8, 8, 8, 11, -2, -1, 18, 5], content="true")
  inspect(min_mm, content="9")
  inspect(br_ab, content="0")
  inspect(br_self, content="6")
  inspect(stab, content="1")
  inspect(idem, content="true")
}

///|
test "b20-canonical-collapse" {
  let (orbit, idem, both, quotient) = @b20.b20_canonical_bridge_collapse()
  inspect(orbit, content="true")
  inspect(idem, content="true")
  inspect(both, content="true")
  inspect(quotient, content="true")
}

///|
test "b20-sturm-extension" {
  let w = @b20.b20_sturm_extension_witness()
  inspect(w.d6_head, content="1")
  inspect(w.d8_head, content="1")
  inspect(w.d6_zero_below, content="true")
  inspect(w.d8_zero_below, content="true")
  inspect(w.d6_q20, content="1613400289468070400")
  inspect(w.d8_q20, content="1598525547088209600")
  inspect(w.eisenstein_identity, content="true")
  inspect(w.s24_det, content="1")
  inspect(w.s24_no_hidden, content="true")
}

///|
test "b20-sturm-kernel-penetration" {
  let (ok, checked) = @b20.b20_sturm_kernel_penetration(78)
  inspect(ok, content="true")
  assert_true(checked > 0)
}

///|
test "b20-group-obstruction" {
  let (m, z_h, h_h, z_f, h_f) = @b20.b20_group_h1_dichotomy(2)
  inspect(m, content="2")
  inspect(z_h, content="8")
  inspect(h_h, content="2")
  inspect(z_f, content="4")
  inspect(h_f, content="1")
  let (s3c, a3c, ratio_fail) = @b20.b20_nonabelian_obstruction_count()
  inspect(s3c, content="2")
  inspect(a3c, content="3")
  inspect(ratio_fail, content="true")
}

///|
test "b20-mahlo-closure" {
  let (mono, steps_bottom, max_steps, fix, meet_ok) = @b20.b20_mahlo_closure_audit()
  inspect(mono, content="true")
  inspect(steps_bottom, content="0")
  inspect(max_steps, content="2")
  inspect(fix, content="2")
  inspect(meet_ok, content="true")
}

///|
test "b20-boundary-extension-theorem" {
  let (t621, t622, t623, t624, t625, t626, t627, wits) = @b20.b20_boundary_extension_theorem()
  inspect(t621, content="true")
  inspect(t622, content="true")
  inspect(t623, content="true")
  inspect(t624, content="true")
  inspect(t625, content="true")
  inspect(t626, content="true")
  inspect(t627, content="true")
  assert_true(wits > 0)
}

// ═════════ 批次二十一：置換同步／視界軸／伽羅瓦作用／分層障礙／真值表對齊 ═════════

///|
test "b21-perm-sync" {
  let (total, consistent, _, nonunit) = @b21.b21_cycle_inconsistency_w3()
  inspect(total, content="216")
  inspect(consistent, content="36")
  inspect(nonunit, content="125")
  let (classes, _, _, _) = @b21.b21_cycle_conjugacy_classes()
  inspect(classes, content="11")
  let (w3, tot3, bad3) = @b21.b21_cycle_inconsistency_by_width(3)
  inspect(w3, content="3")
  inspect(tot3, content="216")
  inspect(bad3, content="180")
  let (_, c, mx, tr) = @b21.b21_perm_class_stats(3)
  inspect(c, content="3")
  inspect(mx, content="3")
  inspect(tr, content="1")
}

///|
test "b21-topology-criteria" {
  let (_, b1_cone, _) = @b21.b21_fan_criterion(5)
  inspect(b1_cone, content="0")
  let (cells, per, stacked, wit) = @b21.b21_obstruction_bundle(3)
  inspect(cells, content="9")
  inspect(per, content="1")
  inspect(stacked, content="3")
  inspect(wit, content="true")
  let (hi, m3, rep) = @b21.b21_ring_holonomy(4)
  inspect(hi, content="3")
  inspect(m3, content="1")
  inspect(rep, content="true")
  let (edges, flips, hol, repair) = @b21.b21_ring_twist_stats(16, 2)
  inspect(edges, content="16")
  inspect(flips, content="2")
  assert_true(repair <= 1)
  let _ = hol
}

///|
test "b21-view-axis" {
  let (b24, b28, d24, d28, same) = @b21.b21_view_sharpness()
  inspect(b24, content="2")
  inspect(b28, content="2")
  inspect(d24, content="true")
  inspect(d28, content="true")
  inspect(same, content="true")
  let (k, dim, bb, nz) = @b21.b21_view_axis_table()[2]
  inspect(k, content="36")
  inspect(dim, content="4")
  inspect(bb, content="3")
  inspect(nz, content="true")
  let (w, ok) = @b21.b21_eisenstein_identity_window()
  inspect(ok, content="true")
  assert_true(w > 0)
  let (_, _, psi, snyder, sl2) = @b21.b21_snyder_horizon(24, 2)
  inspect(psi, content="3")
  inspect(snyder, content="6")
  inspect(sl2, content="2")
}

///|
test "b21-galois-action" {
  let (s3c, v4c, s3s, v4s) = @b21.b21_galois_correspondence_counts()
  inspect(s3c, content="4")
  inspect(v4c, content="5")
  inspect(s3s, content="6")
  inspect(v4s, content="5")
  let (d1, d2, nsq, s3) = @b21.b21_galois_s3_witness()
  inspect(d1, content="-23")
  inspect(d2, content="-108")
  inspect(nsq, content="true")
  inspect(s3, content="true")
  let (nat, reg, _, _) = @b21.b21_burnside_witness()
  inspect(nat, content="1")
  inspect(reg, content="1")
  let (rt, st, ok) = @b21.b21_orbit_stab_witness()
  inspect(rt, content="6")
  inspect(st, content="6")
  inspect(ok, content="true")
}

///|
test "b21-stratified" {
  let (b0, b1, b2, link, chi) = @b21.b21_rp2_witness()
  inspect(b0, content="1")
  inspect(b1, content="1")
  inspect(b2, content="1")
  inspect(link, content="true")
  inspect(chi, content="1")
  let (n, shell, cone, susp, pinch) = @b21.b21_stratified_spectrum(5)
  inspect(n, content="5")
  inspect(shell == (1, 1, 0), content="true")
  inspect(cone == (1, 0, 0), content="true")
  inspect(susp == (1, 0, 1), content="true")
  inspect(pinch == (1, 0, 5), content="true")
  let (cs, cc, csu, b2s, b2p, sm, pm) = @b21.b21_cone_accounting(5)
  inspect(cs, content="0")
  inspect(cc, content="1")
  inspect(csu, content="2")
  inspect(b2s, content="1")
  inspect(b2p, content="5")
  inspect(sm, content="true")
  inspect(pm, content="false")
}

///|
test "b21-ledger-and-criteria" {
  let (tot, c, f, r, nodup) = @b21.b21_ledger_stats()
  inspect(tot, content="21")
  inspect(c, content="18")
  inspect(f, content="3")
  inspect(r, content="0")
  inspect(nodup, content="true")
  let (depth, found, resid) = @b21.b21_residual_separation()
  inspect(depth, content="8")
  inspect(found, content="false")
  inspect(resid, content="true")
  let (crit, ok, sum) = @b21.b21_synthesis_criteria()
  inspect(ok, content="true")
  assert_true(sum > 0)
  let _ = crit
}
