///|
/// cmd/synth/main.mbt — 批次十六自主演算法合成、超優化與深度檢證引擎 CLI
///
/// 用法：
///   moon run cmd/synth --target native
///   moon run cmd/synth --target native -- --deep [--out docs/reports/SYNTH16_campaign.txt]

///|
fn emit_line(sb : StringBuilder, line : String) -> Unit {
  println(line)
  sb.write_string(line)
  sb.write_char('\n')
}

///|
/// 擴充版 Mahlo OCF 標準記號生成器（支援雙參數 CNF 加法與更高係數，供深度戰役探索數千枚標準序數）。
fn expand_ocf_deep_pool(base_stages : Int32, cap : Int32) -> Array[@b16.B16Ocf] {
  let pool = @b16.b16_ocf_cnf_generator(base_stages)
  let one = @b16.b16_ocf_nat(1)
  let two = @b16.b16_ocf_nat(2)
  let try_ins = fn(arr : Array[@b16.B16Ocf], cand : @b16.B16Ocf) -> Unit {
    if arr.length() >= cap || !@b16.b16_ocf_is_std(cand) {
      return
    }
    let (exists, pos) = @b16.b16_ocf_bsearch(arr, cand)
    if !exists {
      arr.insert(pos, cand)
    }
  }
  let snap = pool.copy()
  for x in snap {
    if pool.length() < cap {
      try_ins(pool, @b16.OcfPsiM(x))
      try_ins(pool, @b16.OcfPsiReg(@b16.OcfZero, x))
      try_ins(pool, @b16.OcfPsiReg(one, x))
      try_ins(pool, @b16.OcfPsiReg(two, x))
      try_ins(pool, @b16.b16_ocf_omega_pow(x))
      try_ins(pool, @b16.b16_ocf_add(x, one))
      try_ins(pool, @b16.b16_ocf_add(x, two))
      try_ins(pool, @b16.b16_ocf_add(@b16.OcfMahlo, x))
    }
  }
  pool
}

///|
/// 檢驗 Horn-Club 駐留反射充要條件：`C*(top) ⊆ ⋃_{α ∈ Lim ∩ top} C*(α)`。
fn check_horn_reflection_criterion(fr : @b16.B16Frame) -> Bool {
  let top = fr.n - 1
  let c_top = @b16.b16_min_club_of(fr, top)
  let mut union_below = 0
  for a in 1..<top {
    if @b14.b14_has(fr.lim_mask, a) {
      union_below = union_below | @b16.b16_min_club_of(fr, a)
    }
  }
  @b14.b14_subset(c_top, union_below)
}

///|
fn build_synth_targets() -> Array[(String, Array[Int64], Array[Int64])] {
  [
    (
      "T1_AutMahloTower",
      [2L, 5L, 11L, 23L, 47L, 95L, 191L, 383L],
      [767L, 1535L, 3071L, 6143L],
    ),
    (
      "T2_SingleClubSolovaySplit",
      [0L, 0L, 2L, 12L, 50L, 180L, 602L, 1932L],
      [6050L, 18660L, 57002L, 173052L],
    ),
    (
      "T3_ProperClubSubsets",
      [0L, 2L, 6L, 14L, 30L, 62L, 126L, 254L],
      [510L, 1022L, 2046L, 4094L],
    ),
    (
      "T4_TernaryRBColorings",
      [1L, 3L, 9L, 27L, 81L, 243L, 729L, 2187L],
      [6561L, 19683L, 59049L, 177147L],
    ),
    (
      "T5_SymmetricTernaryPairs",
      [0L, 1L, 4L, 13L, 40L, 121L, 364L, 1093L],
      [3280L, 9841L, 29524L, 88573L],
    ),
    (
      "T6_ShiftedCatalanClosures",
      [1L, 2L, 5L, 14L, 42L, 132L, 429L, 1430L],
      [4862L, 16796L, 58786L, 208012L],
    ),
    (
      "T7_StandardCatalan",
      [1L, 1L, 2L, 5L, 14L, 42L, 132L, 429L],
      [1430L, 4862L, 16796L, 58786L],
    ),
    (
      "T8_CentralBinomialLattice",
      [1L, 2L, 6L, 20L, 70L, 252L, 924L, 3432L],
      [12870L, 48620L, 184756L, 705432L],
    ),
    (
      "T9_OddBinomialLadder",
      [1L, 3L, 10L, 35L, 126L, 462L, 1716L, 6435L],
      [24310L, 92378L, 352716L, 1352078L],
    ),
    (
      "T10_ShiftedFactorials",
      [1L, 2L, 6L, 24L, 120L, 720L, 5040L, 40320L],
      [362880L, 3628800L, 39916800L, 479001600L],
    ),
    (
      "T11_MersenneSubuniverses",
      [0L, 1L, 3L, 7L, 15L, 31L, 63L, 127L],
      [255L, 511L, 1023L, 2047L],
    ),
    (
      "T12_PointedPowerMasks",
      [2L, 3L, 5L, 9L, 17L, 33L, 65L, 129L],
      [257L, 513L, 1025L, 2049L],
    ),
    (
      "T13_QuadStatePairSpace",
      [1L, 4L, 16L, 64L, 256L, 1024L, 4096L, 16384L],
      [65536L, 262144L, 1048576L, 4194304L],
    ),
    (
      "T14_TriangularProjections",
      [0L, 1L, 3L, 6L, 10L, 15L, 21L, 28L],
      [36L, 45L, 55L, 66L],
    ),
    (
      "T15_SimplexIndexFibers",
      [1L, 3L, 6L, 10L, 15L, 21L, 28L, 36L],
      [45L, 55L, 66L, 78L],
    ),
    (
      "T16_Tier2MahloTower",
      [3L, 8L, 18L, 38L, 78L, 158L, 318L, 638L],
      [1278L, 2558L, 5118L, 10238L],
    ),
    (
      "T17_Base3ShiftedTower",
      [1L, 5L, 17L, 53L, 161L, 485L, 1457L, 4373L],
      [13121L, 39365L, 118097L, 354293L],
    ),
    (
      "T18_DoubleFactorialOdd",
      [1L, 3L, 15L, 105L, 945L, 10395L, 135135L, 2027025L],
      [34459425L, 654729075L, 13749310575L, 316234143225L],
    ),
    (
      "T19_CenteredHexagonal",
      [1L, 7L, 19L, 37L, 61L, 91L, 127L, 169L],
      [217L, 271L, 331L, 397L],
    ),
    (
      "T20_TetrahedralFibers",
      [1L, 4L, 10L, 20L, 35L, 56L, 84L, 120L],
      [165L, 220L, 286L, 364L],
    ),
    (
      "T21_VonNeumannBallLattice",
      [1L, 5L, 13L, 25L, 41L, 61L, 85L, 113L],
      [145L, 181L, 221L, 265L],
    ),
    (
      "T22_CullenSubuniverseMasks",
      [1L, 3L, 9L, 25L, 65L, 161L, 385L, 897L],
      [2049L, 4609L, 10241L, 22529L],
    ),
    (
      "T23_WoodallReflectionMasks",
      [1L, 7L, 23L, 63L, 159L, 383L, 895L, 2047L],
      [4607L, 10239L, 22527L, 49151L],
    ),
    (
      "T24_ScaledCatalanHalf",
      [2L, 4L, 10L, 28L, 84L, 264L, 858L, 2860L],
      [9724L, 33592L, 117572L, 416024L],
    ),
  ]
}

///|
fn main {
  let argv = @env.args()
  let mut deep = false
  let mut out_path = ""
  let mut specs_mode = false
  let mut i = 1
  while i < argv.length() {
    if argv[i] == "--deep" {
      deep = true
    } else if argv[i] == "--out" && i + 1 < argv.length() {
      out_path = argv[i + 1]
      i = i + 1
    } else if argv[i] == "--specs" {
      specs_mode = true
    }
    i = i + 1
  }
  if specs_mode {
    let fails = run_synth_specs()
    if fails > 0 {
      abort("synth --specs：規格未通過")
    }
    return
  }
  let sb = StringBuilder()
  emit_line(
    sb, "══════════════════════════════════════════════════════════════════════",
  )
  emit_line(
    sb, "  MoonBit 批次十六 · 自主演算法合成、超優化與極限檢證戰役（A122–A125）",
  )
  emit_line(
    sb,
    "  模式：" + (if deep { "DEEP EXTENDED CAMPAIGN" } else { "STANDARD" }),
  )
  emit_line(
    sb, "══════════════════════════════════════════════════════════════════════",
  )

  // ── Phase 1：黑箱 CEGIS 位元並行演算法合成與矩陣快速冪全域檢證 ──
  emit_line(sb, "")
  emit_line(
    sb, "▶ [Phase 1/5] CEGIS 位元並行駐留／多跳聯集／複合 Mahlo 演算法合成...",
  )
  let cegis_expr_cap = if deep { 4 } else { 3 }
  let max_cegis_n = if deep { 15 } else { 11 }
  let mut p1_synthesized = 0
  let mut p1_all_ok = true
  let mut p1_eval_asts = 0L
  let mut p1_kept_asts = 0L
  let mut p1_matrix_checks = 0L

  let sfr = @b16.b16_std_frame()
  let cfr = @b16.b16_cascade_mahlo_frame()
  // 合成標準骨架與多跳聯集骨架上的各階駐留與複合不動點述詞
  for a in 4..<sfr.n {
    let rep = @b16.b16_cegis_synthesize(
      sfr.n,
      fn(s) { @b16.b16_is_stat_in(sfr, a, s) },
      cegis_expr_cap,
    )
    p1_eval_asts = p1_eval_asts + rep.evaluated_asts.to_int64()
    p1_kept_asts = p1_kept_asts + rep.quotient_kept.to_int64()
    if rep.found {
      p1_synthesized = p1_synthesized + 1
    } else {
      p1_all_ok = false
    }
  }
  for a in [5, 7, 8, 9, 10] {
    let rep = @b16.b16_cegis_synthesize(
      cfr.n,
      fn(s) { @b16.b16_is_stat_in_enum(cfr, a, s) },
      cegis_expr_cap,
    )
    p1_eval_asts = p1_eval_asts + rep.evaluated_asts.to_int64()
    p1_kept_asts = p1_kept_asts + rep.quotient_kept.to_int64()
    if rep.found {
      p1_synthesized = p1_synthesized + 1
      if a == 8 || a == 10 {
        emit_line(
          sb,
          "  [CEGIS 聯集閉包發現] cascade α=" +
          a.to_string() +
          " (|core|=" +
          @b14.b14_popcount(cfr.cores[a]).to_string() +
          " -> |C*|=" +
          @b14.b14_popcount(@b16.b16_min_club_of(cfr, a)).to_string() +
          ") => " +
          rep.code +
          " [rounds=" +
          rep.cegis_rounds.to_string() +
          ", cost=" +
          rep.cost.to_string() +
          "]",
        )
      }
    } else {
      p1_all_ok = false
    }
  }
  // 多規模分層骨架（n = 9..max_cegis_n）上的複合 Mahlo 不動點與二階／三階跡合成 + 快速冪檢證
  for n in 9..<=max_cegis_n {
    let tfr = @b16.b16_tiered_mahlo_frame(n)
    let top = n - 1
    let r_stat = @b16.b16_cegis_synthesize(
      n,
      fn(s) { @b16.b16_is_stat_in(tfr, top, s) },
      cegis_expr_cap,
    )
    let r_m2 = @b16.b16_cegis_synthesize(
      n,
      fn(s) { @b14.b14_has(@b16.b16_mahlo_iter_fast(tfr, 2, s), top) },
      cegis_expr_cap,
    )
    let r_comp = @b16.b16_cegis_synthesize(
      n,
      fn(s) {
        @b16.b16_is_stat_in(tfr, top, s) &&
        @b16.b16_is_stat_in(tfr, top, @b16.b16_mahlo_op(tfr, s))
      },
      cegis_expr_cap,
    )
    for r in [r_stat, r_m2, r_comp] {
      p1_eval_asts = p1_eval_asts + r.evaluated_asts.to_int64()
      p1_kept_asts = p1_kept_asts + r.quotient_kept.to_int64()
      if r.found {
        p1_synthesized = p1_synthesized + 1
      } else {
        p1_all_ok = false
      }
    }
    if n == max_cegis_n {
      emit_line(
        sb,
        "  [CEGIS 複合二階反射] tiered n=" +
        n.to_string() +
        " Stat_top(S)∧Stat_top(M(S)) => " +
        r_comp.code +
        " [rounds=" +
        r_comp.cegis_rounds.to_string() +
        ", masks=" +
        r_comp.learned_masks.to_string() +
        "]",
      )
    }
    for k in 1..<=6 {
      for s in 0..<(1 << n) {
        p1_matrix_checks = p1_matrix_checks + 1L
        if @b16.b16_mahlo_iter_fast(tfr, k, s) !=
          @b16.b16_mahlo_iter(tfr, @b16.OFin(k), s) {
          p1_all_ok = false
        }
      }
    }
  }
  emit_line(
    sb,
    "  => Phase 1 完成：成功合成 " +
    p1_synthesized.to_string() +
    " 組精確 O(1) 位元演算法 | 評估 AST=" +
    p1_eval_asts.to_string() +
    " (商集保留=" +
    p1_kept_asts.to_string() +
    ") | 矩陣快速冪全真檢證=" +
    p1_matrix_checks.to_string() +
    " | ok=" +
    p1_all_ok.to_string(),
  )

  // ── Phase 2：Mahlo OCF + 康托正規形深層閉包與千萬級全序／Hardy 遞降戰役 ──
  emit_line(sb, "")
  emit_line(
    sb, "▶ [Phase 2/5] Mahlo OCF + 康托正規形深層閉包生成與全序三元組壓力檢證...",
  )
  let ocf_pool = if deep {
    expand_ocf_deep_pool(3, 2800)
  } else {
    @b16.b16_ocf_cnf_generator(2)
  }
  let pool_len = ocf_pool.length()
  let strata_cnt : Array[Int32] = [0, 0, 0, 0, 0, 0]
  let mut ocf_std_ok = true
  let mut max_hardy_steps = 0
  let mut hardy_trajectories = 0
  for i in 0..<pool_len {
    let x = ocf_pool[i]
    if !@b16.b16_ocf_is_std(x) {
      ocf_std_ok = false
    }
    if i + 1 < pool_len && @b16.b16_ocf_cmp(x, ocf_pool[i + 1]) >= 0 {
      ocf_std_ok = false
    }
    let st = @b16.b16_ocf_stratum(x)
    strata_cnt[st] = strata_cnt[st] + 1
    // 對全部非零記號檢驗基本序列標準性與嚴格夾擠（極限項嚴格遞增 x[0]<x[1]<x[2]<x，後繼項恆等於前驅 <x）
    if st > 0 {
      let f0 = @b16.b16_ocf_fund_seq(x, 0)
      let f1 = @b16.b16_ocf_fund_seq(x, 1)
      let f2 = @b16.b16_ocf_fund_seq(x, 2)
      if !@b16.b16_ocf_is_std(f0) ||
        !@b16.b16_ocf_is_std(f1) ||
        !@b16.b16_ocf_is_std(f2) ||
        @b16.b16_ocf_cmp(f2, x) >= 0 {
        ocf_std_ok = false
      }
      if @b16.b16_ocf_pred_if_succ(x) is Some(pr) {
        if f0 != pr || f1 != pr || f2 != pr {
          ocf_std_ok = false
        }
      } else if @b16.b16_ocf_cmp(f0, f1) >= 0 || @b16.b16_ocf_cmp(f1, f2) >= 0 {
        ocf_std_ok = false
      }
    }
    // 對全體可數層 [1, Ω₁) 記號執行完整 Hardy 良基遞降直至歸零 OcfZero
    if st == 1 || st == 2 {
      let (term_ok, steps) = @b16.b16_ocf_step_down(x, 0, 500)
      if !term_ok || steps <= 0 {
        ocf_std_ok = false
      }
      hardy_trajectories = hardy_trajectories + 1
      if steps > max_hardy_steps {
        max_hardy_steps = steps
      }
    }
  }
  // 抽取均勻分層樣本執行 N³ 全序傳遞性與反對稱性壓力測試（deep: 720³ = 373,248,000 組！）
  let sample_target = if deep { 720 } else { 80 }
  let stride = if pool_len > sample_target {
    pool_len / sample_target
  } else {
    1
  }
  let sample : Array[@b16.B16Ocf] = []
  let mut idx_s = 0
  while idx_s < pool_len && sample.length() < sample_target {
    sample.push(ocf_pool[idx_s])
    idx_s = idx_s + stride
  }
  let sn = sample.length()
  let mut ocf_triples = 0L
  let cmp_mat : Array[Int32] = [ for _ in 0..<(sn * sn) => 0 ]
  for i in 0..<sn {
    for j in 0..<sn {
      let c = @b16.b16_ocf_cmp(sample[i], sample[j])
      cmp_mat[i * sn + j] = c
      let expected = if i < j { -1 } else if i > j { 1 } else { 0 }
      if c != expected {
        ocf_std_ok = false
      }
    }
  }
  for i in 0..<sn {
    for j in 0..<sn {
      let cij = cmp_mat[i * sn + j]
      for k in 0..<sn {
        ocf_triples = ocf_triples + 1L
        let cjk = cmp_mat[j * sn + k]
        let cik = cmp_mat[i * sn + k]
        if cij < 0 && cjk < 0 && cik >= 0 {
          ocf_std_ok = false
        }
        // 在對角鄰域直接重跑遞迴比較器以施壓真實語法樹比對路徑
        if deep && (i + j + k) % 19 == 0 {
          if @b16.b16_ocf_cmp(sample[i], sample[k]) != cik {
            ocf_std_ok = false
          }
        }
      }
    }
  }
  emit_line(
    sb,
    "  => Phase 2 完成：標準 OCF 記號池=" +
    pool_len.to_string() +
    " 枚 | 分層=[0:" +
    strata_cnt[0].to_string() +
    ", <ε₀:" +
    strata_cnt[1].to_string() +
    ", <Ω₁:" +
    strata_cnt[2].to_string() +
    ", <ψ_M(M):" +
    strata_cnt[3].to_string() +
    ", <M:" +
    strata_cnt[4].to_string() +
    ", ≥M:" +
    strata_cnt[5].to_string() +
    "]",
  )
  emit_line(
    sb,
    "     全序三元組檢驗=" +
    ocf_triples.to_string() +
    " | Hardy 良基軌跡=" +
    hardy_trajectories.to_string() +
    " (最長步數=" +
    max_hardy_steps.to_string() +
    ") | ok=" +
    ocf_std_ok.to_string(),
  )

  // ── Phase 3：OCF 序數複雜度導引之 24 族算術閉式與超幾何遞迴超優化戰役 ──
  emit_line(sb, "")
  emit_line(
    sb, "▶ [Phase 3/5] Mahlo OCF 序數複雜度導引之 24 族演算法合成與閉式降階超優化...",
  )
  let targets = build_synth_targets()
  let arith_cost_cap = if deep { 9 } else { 8 }
  let arith_level_cap = if deep { 3800 } else { 1400 }
  let mut p3_solved = 0
  let mut p3_closed_forms = 0
  let mut p3_extrap_ok = true
  let mut p3_explored = 0L
  let mut p3_classes = 0L
  for entry in targets {
    let (tname, train, holdout) = entry
    let rep = @b16.b16_synth_ocf_guided(train, arith_cost_cap, arith_level_cap)
    p3_explored = p3_explored + rep.explored_asts.to_int64()
    p3_classes = p3_classes + rep.unique_classes.to_int64()
    if rep.found {
      p3_solved = p3_solved + 1
      if !rep.uses_recurrence {
        p3_closed_forms = p3_closed_forms + 1
      }
      let full_expected = train.copy()
      for h in holdout {
        full_expected.push(h)
      }
      let ext_ok = @b16.b16_arith_eval_seq(
          rep.ast,
          train[0],
          full_expected.length(),
        ) ==
        Some(full_expected)
      if !ext_ok {
        p3_extrap_ok = false
      }
      emit_line(
        sb,
        "  [" +
        tname +
        "] => " +
        rep.formula +
        " | OCF μ=" +
        rep.ocf_math +
        " | kind=" +
        (if rep.uses_recurrence { "Recurrence" } else { "ClosedForm(<ω)" }) +
        " | holdout_ok=" +
        ext_ok.to_string(),
      )
    } else {
      p3_extrap_ok = false
      emit_line(sb, "  [" + tname + "] => UNSOLVED")
    }
  }
  emit_line(
    sb,
    "  => Phase 3 完成：24 族命中=" +
    p3_solved.to_string() +
    "/" +
    targets.length().to_string() +
    " (O(1) 閉式降階=" +
    p3_closed_forms.to_string() +
    " 族) | 探索候選 AST=" +
    p3_explored.to_string() +
    " (商集等價類=" +
    p3_classes.to_string() +
    ") | 外推全真=" +
    p3_extrap_ok.to_string(),
  )

  // ── Phase 4：5 狀態前沿自動機 4^24 極限計數 + 大規模紅藍駐留反射全檢 ──
  emit_line(sb, "")
  emit_line(
    sb, "▶ [Phase 4/5] 5 狀態前沿自動機轉移矩陣 DP（擴展至 4^24 對）與紅藍反射戰役...",
  )
  let mut p4_ok = true
  for n in 9..<=24 {
    let tfr = if n == 9 {
      @b16.b16_std_frame()
    } else if n == 11 {
      @b16.b16_cascade_mahlo_frame()
    } else {
      @b16.b16_tiered_mahlo_frame(n)
    }
    let (dp_cnt, fw) = @b16.b16_frontier_split_count_i64(tfr)
    if n <= 12 {
      let exact_cnt = @b16.b16_exact_pair_split_i64(tfr)
      if dp_cnt != exact_cnt {
        p4_ok = false
      }
    }
    if n == 9 || n == 11 || n == 12 || n == 16 || n == 20 || n == 24 {
      emit_line(
        sb,
        "  [Frontier-DP n=" +
        n.to_string() +
        "] 總配對=4^" +
        n.to_string() +
        " | Solovay 交集分裂對數=" +
        dp_cnt.to_string() +
        " | 最大前沿寬度=" +
        fw.to_string(),
      )
    }
  }
  // 在滿足 Horn 反射準則的 12 節點分層骨架上窮舉 3^11 = 177,147 組互斥紅藍著色反射！
  let refl_n = if deep { 12 } else { 9 }
  let rfr = if refl_n == 9 {
    @b16.b16_std_frame()
  } else {
    @b16.b16_tiered_mahlo_frame(12)
  }
  let crit_ok = check_horn_reflection_criterion(rfr)
  let top_r = rfr.n - 1
  let mut p3_top = 1
  for _ in 0..<top_r {
    p3_top = p3_top * 3
  }
  let mut rb_checked = 0L
  let mut rb_stat_reflected = 0L
  for col in 0..<p3_top {
    rb_checked = rb_checked + 1L
    let mut tmp = col
    let mut r_m = 0
    let mut b_m = 0
    for bit in 0..<top_r {
      let d = tmp % 3
      tmp = tmp / 3
      if d == 1 {
        r_m = r_m | (1 << bit)
      } else if d == 2 {
        b_m = b_m | (1 << bit)
      }
    }
    let s_u = r_m | b_m
    let wit = @b16.b16_stat_reflect_red_gen(rfr, top_r, s_u, r_m)
    let has_reg_refl = @b16.b16_below(@b16.b16_mahlo_op(rfr, s_u), top_r) != 0
    let has_m2 = @b14.b14_has(
      @b16.b16_mahlo_op(rfr, @b16.b16_mahlo_op(rfr, s_u)),
      top_r,
    )
    if wit.trace_stationary != has_m2 {
      p4_ok = false
    }
    if has_reg_refl {
      if (wit.winning_color != 0 && wit.winning_color != 1) ||
        wit.min_refl_alpha <= 0 ||
        wit.min_refl_alpha >= top_r ||
        !@b16.b16_is_stat_in(rfr, wit.min_refl_alpha, wit.mono_slice) {
        p4_ok = false
      } else {
        rb_stat_reflected = rb_stat_reflected + 1L
      }
    } else if wit.min_refl_alpha != -1 {
      p4_ok = false
    }
  }
  if !crit_ok {
    p4_ok = false
  }
  emit_line(
    sb,
    "  => Phase 4 完成：Horn 反射充要條件=" +
    crit_ok.to_string() +
    " | 互斥紅藍著色全檢 (3^" +
    top_r.to_string() +
    ")=" +
    rb_checked.to_string() +
    " (駐留反射命中=" +
    rb_stat_reflected.to_string() +
    ") | ok=" +
    p4_ok.to_string(),
  )

  // ── Phase 5：強連通互歸納-遞歸 IIRD 宇宙文法探索與記憶化 DAG 超優化 ──
  emit_line(sb, "")
  emit_line(
    sb, "▶ [Phase 5/5] 強連通互歸納-遞歸 IIRD 宇宙文法探索與單一外部 Mahlo 反射...",
  )
  let iird_rounds = if deep { 3 } else { 2 }
  let iird_cap = if deep { 144 } else { 48 }
  let (iird_ok, iird_tested, iird_scc, iird_peak, iird_saved) = @b16.b16_synth_optimal_iird(
    iird_rounds, iird_cap,
  )
  emit_line(
    sb,
    "  => Phase 5 完成：測試規格=" +
    iird_tested.to_string() +
    " | 強連通 SCC 嵌入單一外部 Mahlo 宇宙=" +
    iird_scc.to_string() +
    " 族 | 峰值代數摺疊值=" +
    iird_peak.to_string() +
    " | DAG 記憶化節省遍歷節點數=" +
    iird_saved.to_string() +
    " | ok=" +
    iird_ok.to_string(),
  )

  let grand_ok = p1_all_ok && ocf_std_ok && p3_extrap_ok && p4_ok && iird_ok
  emit_line(sb, "")
  emit_line(
    sb, "══════════════════════════════════════════════════════════════════════",
  )
  emit_line(
    sb,
    "  自主合成戰役總結：" +
    (if grand_ok { "[ALL PHASES PASS]" } else { "[FAILURE DETECTED]" }) +
    " | 合成演算法總數=" +
    (p1_synthesized + p3_solved + iird_scc).to_string(),
  )
  emit_line(
    sb, "══════════════════════════════════════════════════════════════════════",
  )
  if out_path != "" {
    @fs.write_string_to_file(out_path, sb.to_string()) catch {
      @fs.IOError(m) => println("寫入失敗 " + out_path + ": " + m)
    }
  }
}
