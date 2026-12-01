///|
/// cmd/emerg/main.mbt — 批次二十二「十二拼圖相變掃描、湧現智能體社會與 RTX 6000 戰役規格匯出」獨立執行器
///
/// 用法：
///   moon run cmd/emerg --target native -- --check
///   moon run cmd/emerg --target native -- --sweep
///   moon run cmd/emerg --target native -- --society
///   moon run cmd/emerg --target native -- --export-spec <json_path>

///|
/// 四軸相變掃描：精確列印認識論視界滲流、博弈紅皇后旋度相變、SOC 雪崩恆溫與集體符號頓悟曲線。
fn run_phase_sweeps() -> Bool {
  println(
    "=== [SWEEP 1/4] 認識論視界滲流結晶曲線（primes=[2,3,5,7,11], M=2310, x*=1729） ===",
  )
  let primes : Array[Int32] = [2, 3, 5, 7, 11]
  let chain_edges : Array[(Int32, Int32)] = [(0, 1), (1, 2), (2, 3), (3, 4)]
  let mut perc_monotone = true
  let mut prev_amb = 2311
  for e_cnt in 0..<=4 {
    let sub : Array[(Int32, Int32)] = [ for i in 0..<e_cnt => chain_edges[i] ]
    let (csz, compat, gain) = @b22.b22_horizon_percolation_gluing(
      primes, 1729, sub,
    )
    if compat >= prev_amb {
      perc_monotone = false
    }
    prev_amb = compat
    println(
      "  edges=" +
      e_cnt.to_string() +
      " | cluster_V=" +
      csz.to_string() +
      " | compatible_global_sections |Γ|=" +
      compat.to_string() +
      " | synergy_compression=" +
      gain.to_string() +
      "x",
    )
  }

  println(
    "=== [SWEEP 2/4] 博弈論霍奇旋度比例 α 相變曲線（理論臨界點 α_c = 1/3） ===",
  )
  let alphas : Array[(Int64, Int64)] = [
    (0L, 1L),
    (1L, 5L),
    (3L, 10L),
    (33L, 100L),
    (34L, 100L),
    (2L, 5L),
    (4L, 5L),
  ]
  let mut rq_exact = true
  for pair in alphas {
    let alpha = @core.Rat::make(pair.0, pair.1)
    let flow = @b22.b22_coupled_game_flow(alpha)
    let (nash_cnt, conv, cyc_len) = @b22.b22_game_c4_dynamics(flow, 8)
    let is_sub = pair.0 * 3L < pair.1
    if is_sub && (!conv || nash_cnt != 1 || cyc_len != 0) {
      rq_exact = false
    }
    if !is_sub && (conv || nash_cnt != 0 || cyc_len != 4) {
      rq_exact = false
    }
    println(
      "  alpha=" +
      alpha.to_string() +
      " | pure_Nash=" +
      nash_cnt.to_string() +
      " | max_limit_cycle=" +
      cyc_len.to_string() +
      " | phase=" +
      (if conv { "POTENTIAL_CONVERGENT" } else { "RED_QUEEN_VORTEX" }),
    )
  }

  println(
    "=== [SWEEP 3/4] 離散雪崩增益掃描 vs 自組織臨界恆溫器（V=12） ===",
  )
  for k in [2, 4, 6, 8, 10, 14, 20] {
    let av = @b22.b22_avalanche_cascade_size(12, k)
    println(
      "  fixed_gain K=" +
      k.to_string() +
      " -> avalanche_size=" +
      av.to_string() +
      "/12",
    )
  }
  let (k_star, av_star, soc_ok) = @b22.b22_soc_thermostat_run(12, 2, 20)
  println(
    "  SOC_thermostat -> pinned K*=" +
    k_star.to_string() +
    ", critical_avalanche=" +
    av_star.to_string() +
    "/12, edge_of_chaos=" +
    soc_ok.to_string(),
  )

  println(
    "=== [SWEEP 4/4] 黏合視界長度 m 驅動『集體符號頓悟（Grokking）』曲線 ===",
  )
  let truth : Array[Int64] = [
    0L, 0L, 2L, 12L, 50L, 180L, 602L, 1932L, 6050L, 18660L, 57002L, 173052L,
  ]
  let mut grok_ok = true
  for m in [3, 4, 5, 6, 7] {
    let prefix : Array[Int64] = [ for i in 0..<m => truth[i] ]
    let rep = @b16.b16_synth_ocf_guided(prefix, 8, 500)
    let mut ood_hits = 0
    let ood_tot = 12 - m
    match @b16.b16_arith_eval_seq(rep.ast, truth[0], 12) {
      Some(seq) =>
        for idx in m..<12 {
          if seq[idx] == truth[idx] {
            ood_hits = ood_hits + 1
          }
        }
      None => ()
    }
    if m == 3 && ood_hits != 0 {
      grok_ok = false
    }
    if m >= 6 && ood_hits != ood_tot {
      grok_ok = false
    }
    println(
      "  glued_horizon m=" +
      m.to_string() +
      " | ocf_rank=" +
      rep.ocf_math +
      " | formula=" +
      rep.formula +
      " | OOD_exact=" +
      ood_hits.to_string() +
      "/" +
      ood_tot.to_string(),
    )
  }
  perc_monotone && rq_exact && soc_ok && grok_ok
}

///|
/// 執行跨世代湧現智能體社會追蹤（Topological MAP-Elites + UMahloSub 自舉 + 守衛審計）。
fn run_society_trace() -> Bool {
  println(
    "=== [SOCIETY] 拓撲 MAP-Elites + 開放內部 Mahlo 宇宙四世代自舉社會追蹤 ===",
  )
  let (gr_err, qd_err, niches, qd_ok) = @b22.b22_map_elites_stepping_stone_theorem()
  println(
    "  MAP-Elites vs Greedy EA: greedy_stuck_err=" +
    gr_err.to_string() +
    ", map_elites_err=" +
    qd_err.to_string() +
    ", active_niches=" +
    niches.to_string(),
  )
  let (rt_ok, caps, climb_ok, open_ok, rebel_blk) = @b22.b22_mahlo_society_self_objectification_theorem()
  for g in 0..<caps.length() {
    println(
      "  Generation G" +
      g.to_string() +
      " -> UMahloSub(f_" +
      g.to_string() +
      ") decoded_El_M_capacity=" +
      caps[g].to_string() +
      " (roundtrip_verified=" +
      rt_ok.to_string() +
      ")",
    )
  }
  println(
    "  Palmgren-Setzer Guard: open_elim_safe=" +
    open_ok.to_string() +
    ", closed_self_ref_rebel_blocked=" +
    rebel_blk.to_string(),
  )
  qd_ok && rt_ok && climb_ok && open_ok && rebel_blk
}

///|
/// 匯出供 RTX PRO 6000 96GB（CUDA + LLM/EA 混合戰役）直接讀取之地面真值規格 JSON。
fn build_rtx6000_spec_json() -> String {
  let (_, _, u_chk) = @b22.b22_twelve_puzzle_master_unification()
  "{\n" +
  "  \"project\": \"arena/langlands\",\n" +
  "  \"batch\": 22,\n" +
  "  \"theorems\": \"T645-T664\",\n" +
  "  \"algorithms\": \"A201-A210\",\n" +
  "  \"master_unification_checksum\": " +
  u_chk.to_string() +
  ",\n" +
  "  \"exact_critical_thresholds\": {\n" +
  "    \"red_queen_curl_alpha_c\": \"1/3\",\n" +
  "    \"block_rg_majority3_p_c\": \"1/2\",\n" +
  "    \"block_rg_critical_eigenvalue\": \"3/2\",\n" +
  "    \"hodge_cone_surgery_j_c\": \"mu_cone / ||omega_harm||^2\",\n" +
  "    \"byzantine_b4_clean_bound\": \"f < (V - u) / 2\"\n" +
  "  },\n" +
  "  \"gpu_campaign_budget\": {\n" +
  "    \"device\": \"NVIDIA RTX PRO 6000 Blackwell 96GB GDDR7\",\n" +
  "    \"max_wallclock_hours\": 24,\n" +
  "    \"stages\": [\n" +
  "      {\"id\": 1, \"hours\": 3, \"task\": \"CUDA Sheaf-Hodge & Non-Abelian S_w Percolation Phase Diagram (N<=4096, w<=32)\"},\n" +
  "      {\"id\": 2, \"hours\": 5, \"task\": \"CUDA Game-Hodge Curl Tax & SOC Thermostat Multi-Scale Sweep\"},\n" +
  "      {\"id\": 3, \"hours\": 10, \"task\": \"vLLM FP8 Local Proposer + MoonBit E-Graph/OCF Verifier Symbolic Grokking Loop\"},\n" +
  "      {\"id\": 4, \"hours\": 6, \"task\": \"Topological MAP-Elites + UMahloSub 12-Generation Society & Ablation Suite\"}\n" +
  "    ]\n" +
  "  },\n" +
  "  \"grokking_targets\": [\n" +
  "    {\"name\": \"SolovaySingleClubSplit\", \"seq\": [0, 0, 2, 12, 50, 180, 602, 1932, 6050, 18660], \"m_sub\": 3, \"m_c\": 4},\n" +
  "    {\"name\": \"AutMahloTower\", \"seq\": [2, 5, 11, 23, 47, 95, 191, 383, 767, 1535], \"m_sub\": 2, \"m_c\": 4}\n" +
  "  ]\n" +
  "}\n"
}

///|
fn main {
  let args = @env.args()
  let mut mode_sweep = false
  let mut mode_society = false
  let mut mode_report = false
  let mut mode_report23 = false
  let mut export_path = ""
  let mut export_dast_path = ""
  let mut denoise_in_path = ""
  let mut denoise_out_path = ""
  let mut exact_in_path = ""
  let mut exact_out_path = ""
  let mut oeis_in_path = ""
  let mut oeis_out_path = ""
  let mut i = 1
  while i < args.length() {
    let a = args[i]
    if a == "--sweep" {
      mode_sweep = true
    } else if a == "--society" {
      mode_society = true
    } else if a == "--report" {
      mode_report = true
    } else if a == "--report23" {
      mode_report23 = true
    } else if a == "--export-spec" && i + 1 < args.length() {
      export_path = args[i + 1]
      i = i + 1
    } else if a == "--export-dast-corpus" && i + 1 < args.length() {
      export_dast_path = args[i + 1]
      i = i + 1
    } else if a == "--denoise-batch" && i + 2 < args.length() {
      denoise_in_path = args[i + 1]
      denoise_out_path = args[i + 2]
      i = i + 2
    } else if a == "--eval-exact-batch" && i + 2 < args.length() {
      exact_in_path = args[i + 1]
      exact_out_path = args[i + 2]
      i = i + 2
    } else if a == "--solve-oeis-batch" && i + 2 < args.length() {
      oeis_in_path = args[i + 1]
      oeis_out_path = args[i + 2]
      i = i + 2
    }
    i = i + 1
  }

  if oeis_in_path != "" && oeis_out_path != "" {
    let raw_tsv = @fs.read_file_to_string(oeis_in_path) catch {
      _ => {
        println("[FAIL] solve-oeis-batch read error: " + oeis_in_path)
        panic()
      }
    }
    let out_json = @b23.b24_run_tsv_oeis_batch(raw_tsv)
    @fs.write_string_to_file(oeis_out_path, out_json) catch {
      _ => {
        println("[FAIL] solve-oeis-batch write error: " + oeis_out_path)
        panic()
      }
    }
    println("[OK] Batch 24 universal OEIS kernel solved -> " + oeis_out_path)
    return
  }

  if exact_in_path != "" && exact_out_path != "" {
    let raw_tsv = @fs.read_file_to_string(exact_in_path) catch {
      _ => {
        println("[FAIL] eval-exact-batch read error: " + exact_in_path)
        panic()
      }
    }
    let out_json = @b23.b23_run_tsv_exact_eval(raw_tsv)
    @fs.write_string_to_file(exact_out_path, out_json) catch {
      _ => {
        println("[FAIL] eval-exact-batch write error: " + exact_out_path)
        panic()
      }
    }
    println("[OK] Batch 23 exact TIR kernel evaluated -> " + exact_out_path)
    return
  }

  if denoise_in_path != "" && denoise_out_path != "" {
    let raw_tsv = @fs.read_file_to_string(denoise_in_path) catch {
      _ => {
        println("[FAIL] denoise-batch read error: " + denoise_in_path)
        panic()
      }
    }
    let out_json = @b23.b23_run_tsv_batch_denoise(raw_tsv)
    @fs.write_string_to_file(denoise_out_path, out_json) catch {
      _ => {
        println("[FAIL] denoise-batch write error: " + denoise_out_path)
        panic()
      }
    }
    println("[OK] Batch 23 dAST kernel verified -> " + denoise_out_path)
    return
  }

  if export_dast_path != "" {
    let corpus_json = @b23.b23_export_corpus_json()
    @fs.write_string_to_file(export_dast_path, corpus_json) catch {
      _ => {
        println("[FAIL] export-dast-corpus write error: " + export_dast_path)
        panic()
      }
    }
    println("[OK] Exported Batch 23 dAST corpus -> " + export_dast_path)
    if !mode_report &&
      !mode_report23 &&
      !mode_sweep &&
      !mode_society &&
      export_path == "" {
      return
    }
  }

  let rep22 = @reports.report22()
  let rep23 = @reports.report23()
  if mode_report {
    println(rep22)
  }
  if mode_report23 {
    println(rep23)
  }
  let pass23 = @common.b_sh_count_sub(rep23, "[PASS]")
  let fail23 = @common.b_sh_count_sub(rep23, "[FAIL]")
  let pass_cnt = @common.b_sh_count_sub(rep22, "[PASS]")
  let fail_cnt = @common.b_sh_count_sub(rep22, "[FAIL]")
  let (u_all, u_cnt, u_chk) = @b22.b22_twelve_puzzle_master_unification()
  let (l_tot, l_comp, l_fw, l_res, l_neg) = @b22.b22_evidence_and_neg_witness_ledger()

  println("[cmd/emerg] Batch 22 Emergence & Phase-Transition Verification Gate")
  println(
    "  report22: PASS=" +
    pass_cnt.to_string() +
    ", FAIL=" +
    fail_cnt.to_string() +
    " | MasterUnification=" +
    u_cnt.to_string() +
    "/8 (checksum=" +
    u_chk.to_string() +
    ")",
  )
  println(
    "  Ledger: total=" +
    l_tot.to_string() +
    " (Computed=" +
    l_comp.to_string() +
    ", Framework=" +
    l_fw.to_string() +
    ", Residual=" +
    l_res.to_string() +
    "), NegWitnessesAllActive=" +
    l_neg.to_string(),
  )

  let mut ok = pass_cnt == 30 &&
    fail_cnt == 0 &&
    pass23 == 23 &&
    fail23 == 0 &&
    u_all &&
    l_neg
  println(
    "  report23: PASS=" + pass23.to_string() + ", FAIL=" + fail23.to_string(),
  )
  if mode_sweep {
    ok = run_phase_sweeps() && ok
  }
  if mode_society {
    ok = run_society_trace() && ok
  }
  if export_path != "" {
    let spec_json = build_rtx6000_spec_json()
    @fs.write_string_to_file(export_path, spec_json) catch {
      _ => {
        println("[FAIL] export-spec write error: " + export_path)
        panic()
      }
    }
    println("  Exported RTX 6000 campaign spec -> " + export_path)
  }
  if !ok {
    println("[FAIL] cmd/emerg gate failed!")
    panic()
  }
  println("[OK] All Batch 22 emergence & phase-transition checks green.")
}
