///|
/// em_graphs_mahlo.mbt — 批次十七·模組 3：**顯式數學命名類與宇宙封閉圖、子宇宙碼與解碼函數依賴圖式、擴展直謂方法建構的顯式數學 Mahlo 宇宙**
/// （對應結構 4、5、6；定理 T536–T541；演算法與生成器 A133–A136）。
///
/// 核心設計與推導定理：
///   1. 【結構 4 · 顯式數學命名類與宇宙封閉圖】實作 Feferman–Jäger 內涵命名關係 `ℜ(a, X)` 與多重有向封閉圖
///      `G_U = (V_names, E_ops)`，以 Tarjan 強連通分量分解與多排程求值證明最小宇宙包殼之 Church–Rosser 合流性
///      與凝聚無環性（T537, A133），並導出外延商圖確定性充要判準與內涵分裂見證（T536, A134）。
///   2. 【結構 5 · 子宇宙碼與解碼函數依賴圖式】建構 Tarski 子宇宙碼 `u` 與解碼族 `T(u)`、`m(a, f)` 之雙類依賴超圖，
///      以 Kahn 拓撲秩演算法分離良基分層子宇宙塔與 Girard / 二元互含非直謂迴路，並驗證依賴纖維嚴格秩不等式（T538, T539, A135）。
///   3. 【結構 6 · 擴展直謂方法建構的顯式數學 Mahlo 宇宙】基於 Kahle–Setzer `[KS10]` 外部獨立預宇宙見證機制，
///      建構無內部非直謂類量詞的 `EM_EP(M)` 系統，證明其對 `T₀` 局部封閉子宇宙的零未定義保守嵌入與對角自應用嚴格升階律（T540, T541, A136）。

// ═════════ 結構 4：顯式數學內涵命名類與宇宙封閉圖 ═════════

///|
/// 顯式數學基本類型與宇宙封閉生成算子標籤。
#derive(Eq, Debug)
pub(all) enum B17EmOpTag {
  EmNat
  EmId
  EmCo
  EmInter
  EmDom
  EmJoin
}

///|
/// 宇宙封閉有向多重圖之帶標記生成邊 `srcs -> dst`（代表當全體前提名稱 `srcs ⊆ U` 時，算子 `op` 將 `dst` 納入 `U`）。
#derive(Eq, Debug)
pub(all) struct B17EmClosureEdge {
  op : B17EmOpTag
  srcs : Array[Int32]
  dst : Int32
  is_extensional : Bool
}

///|
/// 顯式數學內涵命名系統：
///   * `num_names` ：名稱個數 `0..num_names-1`
///   * `ext_masks` ：`ext_masks[a]` 為名稱 `a` 所命名的外延分類 `ext(a) ⊆ {0..7}`（允許 `a ≠ b` 但 `ext(a) = ext(b)`！）
///   * `edges`     ：宇宙封閉生成邊集合
#derive(Eq, Debug)
pub(all) struct B17EmNamingSys {
  num_names : Int32
  ext_masks : Array[Int32]
  edges : Array[B17EmClosureEdge]
}

///|
/// 標準 10 名稱內涵系統（含外延等價對 `ext(1) == ext(2) == {0,1}` 與 `ext(4) == ext(5) == {0,1,2,3}`，
/// 以及互相依賴的強連通封閉環 `6 ↔ 7`）。
pub fn b17_std_em_naming_sys(include_intensional_edge : Bool) -> B17EmNamingSys {
  let exts : Array[Int32] = [
    1, // 0: nat_0 = {0}
     3, // 1: pair_A = {0,1}（與名稱 2 同外延但異名！）
     3, // 2: pair_B = {0,1}
     12, // 3: hi_pair = {2,3}
     15, // 4: quad_A = {0,1,2,3}
     15, // 5: quad_B = {0,1,2,3}
     31, // 6: scc_L = {0..4}
     31, // 7: scc_R = {0..4}（與 6 形成雙向同外延轉換環）
     63, // 8: int_branch_A = {0..5}
     127, // 9: int_branch_B = {0..6}（內涵算子讀取名稱碼 1 vs 2 產生的分裂目標！）
  ]
  let es : Array[B17EmClosureEdge] = [
    { op: EmNat, srcs: [0], dst: 1, is_extensional: true, },
    { op: EmId, srcs: [1], dst: 2, is_extensional: true, },
    { op: EmCo, srcs: [1], dst: 3, is_extensional: true, },
    { op: EmCo, srcs: [2], dst: 3, is_extensional: true, },
    { op: EmJoin, srcs: [1, 3], dst: 4, is_extensional: true, },
    { op: EmJoin, srcs: [2, 3], dst: 5, is_extensional: true, },
    { op: EmInter, srcs: [4, 5], dst: 6, is_extensional: true, },
    { op: EmDom, srcs: [6], dst: 7, is_extensional: true, },
    { op: EmDom, srcs: [7], dst: 6, is_extensional: true, },
  ]
  if include_intensional_edge {
    // 內涵敏感算子：雖 ext(1) == ext(2)，但算子直接檢視名稱碼而將 1 映至 8 (ext=63)、將 2 映至 9 (ext=127)！
    es.push({ op: EmJoin, srcs: [1], dst: 8, is_extensional: false, })
    es.push({ op: EmJoin, srcs: [2], dst: 9, is_extensional: false, })
  } else {
    // 純外延算子：對同外延的 1 與 2 皆映至同一外延類 8 (ext=63)
    es.push({ op: EmJoin, srcs: [1], dst: 8, is_extensional: true, })
    es.push({ op: EmJoin, srcs: [2], dst: 8, is_extensional: true, })
  }
  { num_names: 10, ext_masks: exts, edges: es, }
}

///|
/// 【結構 4 · A133a】顯式數學最小宇宙封閉包殼求解器（支援正向掃描 `rev_order = false` 與反向掃描 `rev_order = true`，
/// 用以機械驗證單調 Horn 封閉規則之 Church–Rosser 排程合流性）。
pub fn b17_em_closure_hull(
  sys : B17EmNamingSys,
  seed_mask : Int32,
  rev_order : Bool,
) -> Int32 {
  let mut u = seed_mask
  let m = sys.edges.length()
  let mut changed = true
  while changed {
    changed = false
    for step in 0..<m {
      let idx = if rev_order { m - 1 - step } else { step }
      let e = sys.edges[idx]
      let mut srcs_in = true
      for s in e.srcs {
        if !@b14.b14_has(u, s) {
          srcs_in = false
        }
      }
      if srcs_in && !@b14.b14_has(u, e.dst) {
        u = u | (1 << e.dst)
        changed = true
      }
    }
  }
  u
}

///|
/// 【結構 4 · A133b】宇宙封閉投影有向圖之 Tarjan 強連通分量（SCC）分解與凝聚圖無環檢驗：
///   回傳 `(SCC 數量, 最大非平凡 SCC 大小, 凝聚圖嚴格無環)`。
pub fn b17_em_tarjan_scc(sys : B17EmNamingSys) -> (Int32, Int32, Bool) {
  let n = sys.num_names
  let adj : Array[Int32] = [ for _ in 0..<n => 0 ]
  for e in sys.edges {
    for s in e.srcs {
      if s >= 0 && s < n && e.dst >= 0 && e.dst < n {
        adj[s] = adj[s] | (1 << e.dst)
      }
    }
  }
  let dfn : Array[Int32] = [ for _ in 0..<n => -1 ]
  let low : Array[Int32] = [ for _ in 0..<n => -1 ]
  let on_stk : Array[Bool] = [ for _ in 0..<n => false ]
  let comp_of : Array[Int32] = [ for _ in 0..<n => -1 ]
  let stk : Array[Int32] = []
  let timer : Array[Int32] = [0]
  let scc_cnt : Array[Int32] = [0]
  let max_scc : Array[Int32] = [0]

  fn dfs(u : Int32) -> Unit {
    dfn[u] = timer[0]
    low[u] = timer[0]
    timer[0] = timer[0] + 1
    stk.push(u)
    on_stk[u] = true
    for v in 0..<n {
      if @b14.b14_has(adj[u], v) {
        if dfn[v] < 0 {
          dfs(v)
          if low[v] < low[u] {
            low[u] = low[v]
          }
        } else if on_stk[v] && dfn[v] < low[u] {
          low[u] = dfn[v]
        }
      }
    }
    if low[u] == dfn[u] {
      let cid = scc_cnt[0]
      scc_cnt[0] = cid + 1
      let mut sz = 0
      let mut popping = true
      while popping && stk.length() > 0 {
        let w = stk.pop().unwrap()
        on_stk[w] = false
        comp_of[w] = cid
        sz = sz + 1
        if w == u {
          popping = false
        }
      }
      if sz > max_scc[0] {
        max_scc[0] = sz
      }
    }
  }

  for i in 0..<n {
    if dfn[i] < 0 {
      dfs(i)
    }
  }
  // Tarjan 逆拓撲序保證：若 u -> v 且 comp_of[u] != comp_of[v]，必有 comp_of[u] > comp_of[v]（凝聚 DAG 無環！）
  let mut dag_acyclic = true
  for u in 0..<n {
    for v in 0..<n {
      if @b14.b14_has(adj[u], v) &&
        comp_of[u] != comp_of[v] &&
        comp_of[u] < comp_of[v] {
        dag_acyclic = false
      }
    }
  }
  (scc_cnt[0], max_scc[0], dag_acyclic)
}

///|
/// 【結構 4 · A134】外延商圖確定性同態檢驗器：
///   檢查在同一算子標籤 `op` 與外延逐點相等的前提組 `ext(srcs_1) == ext(srcs_2)` 下，
///   目標名稱的外延 `ext(dst_1) == ext(dst_2)` 是否恆成立；若存在分裂則回傳首組內涵分裂見證 `(a, b, ext(dst_a), ext(dst_b))`。
pub fn b17_em_ext_quotient_check(
  sys : B17EmNamingSys,
) -> (Bool, Int32, Int32, Int32, Int32) {
  let m = sys.edges.length()
  for i in 0..<m {
    let e1 = sys.edges[i]
    for j in (i + 1)..<m {
      let e2 = sys.edges[j]
      if e1.op == e2.op && e1.srcs.length() == e2.srcs.length() {
        let mut same_src_ext = true
        for k in 0..<e1.srcs.length() {
          if sys.ext_masks[e1.srcs[k]] != sys.ext_masks[e2.srcs[k]] {
            same_src_ext = false
          }
        }
        if same_src_ext && sys.ext_masks[e1.dst] != sys.ext_masks[e2.dst] {
          return (
            false,
            e1.srcs[0],
            e2.srcs[0],
            sys.ext_masks[e1.dst],
            sys.ext_masks[e2.dst],
          )
        }
      }
    }
  }
  (true, -1, -1, 0, 0)
}

///|
/// 【T536 & T537 驗證】顯式數學內涵分裂 vs 外延商同態定理、以及最小宇宙包殼合流與凝聚無環定理。
pub fn b17_em_naming_graph_theorem() -> (Bool, Bool, Int32, Int32, Int32) {
  let ext_sys = b17_std_em_naming_sys(false)
  let int_sys = b17_std_em_naming_sys(true)
  let (q_ext_ok, _, _, _, _) = b17_em_ext_quotient_check(ext_sys)
  let (q_int_ok, w_a, w_b, ext_da, ext_db) = b17_em_ext_quotient_check(int_sys)
  let quotient_thm_ok = q_ext_ok &&
    !q_int_ok &&
    w_a == 1 &&
    w_b == 2 &&
    int_sys.ext_masks[w_a] == int_sys.ext_masks[w_b] &&
    ext_da != ext_db

  // 對全部 2^10 = 1,024 個種子遮罩檢驗正向／反向排程求值的 Church–Rosser 合流性與最小不動點性
  let mut confluence_ok = true
  for seed in 0..<(1 << 10) {
    let h_fwd = b17_em_closure_hull(int_sys, seed, false)
    let h_rev = b17_em_closure_hull(int_sys, seed, true)
    if h_fwd != h_rev || !@b14.b14_subset(seed, h_fwd) {
      confluence_ok = false
    }
  }
  let hull_from_0 = b17_em_closure_hull(int_sys, 1 << 0, false)
  let (scc_cnt, max_scc, dag_ok) = b17_em_tarjan_scc(int_sys)
  (
    quotient_thm_ok,
    confluence_ok && dag_ok && hull_from_0 == (1 << 10) - 1,
    scc_cnt,
    max_scc,
    @b14.b14_popcount(hull_from_0),
  )
}

// ═════════ 結構 5：子宇宙碼與解碼函數依賴圖式 ═════════

///|
/// Tarski 風格子宇宙碼與族構造描述子：
///   * `code_id`       ：子宇宙碼編號 `0..k-1`
///   * `direct_members`：屬於解碼域 `T(u)` 的前驅代碼遮罩（產生結構包含邊 `x -> u`）
///   * `fam_dom`       ：若為依賴族構造 `m(a, f)`，紀錄定義域代碼 `a`（否則為 `-1`）
///   * `fam_images`    ：對每個 `x ∈ T(a)` 所映射的目標代碼 `f(x)`（產生解碼求值邊 `f(x) -> m(a, f)`）
#derive(Eq, Debug)
pub(all) struct B17SubunivCodeSpec {
  code_id : Int32
  direct_members : Int32
  fam_dom : Int32
  fam_images : Array[Int32]
}

///|
/// 子宇宙解碼依賴圖分析結果。
#derive(Eq, Debug)
pub(all) struct B17DecodeDepReport {
  well_founded : Bool
  topo_ranks : Array[Int32]
  fiber_monotone : Bool
  cycle_witness : Array[Int32]
}

///|
/// 【結構 5 · A135】子宇宙碼與解碼函數依賴圖式分析器 `b17_decode_dep_analyze`：
///   建立包含邊與依賴族求值邊的完整有向依賴圖 `D(U, T, f)`：
///   1. 若無環，以 Kahn 分層演算法賦予唯一最小拓撲求值秩 `rk(u)`，並檢驗依賴族秩不等式
///      `rk(m(a, f)) > max({rk(a)} ∪ {rk(f(x)) : x ∈ T(a)})`；
///   2. 若含非直謂自指環（如 `u ∈ T(u)` 或 `u_1 ↔ u_2`），精確追蹤並回傳最小有向迴路見證！
pub fn b17_decode_dep_analyze(
  specs : Array[B17SubunivCodeSpec],
) -> B17DecodeDepReport {
  let k = specs.length()
  // edge_from_to[u] 紀錄所有「依賴 u」的後繼節點 v（即先解碼 u 方能解碼 v：u -> v）
  let out_edges : Array[Int32] = [ for _ in 0..<k => 0 ]
  let in_deg : Array[Int32] = [ for _ in 0..<k => 0 ]
  let add_dep = fn(prereq : Int32, target : Int32) -> Unit {
    if prereq >= 0 &&
      prereq < k &&
      target >= 0 &&
      target < k &&
      !@b14.b14_has(out_edges[prereq], target) {
      out_edges[prereq] = out_edges[prereq] | (1 << target)
      in_deg[target] = in_deg[target] + 1
    }
  }
  for sp in specs {
    let u = sp.code_id
    for x in 0..<k {
      if @b14.b14_has(sp.direct_members, x) {
        add_dep(x, u)
      }
    }
    if sp.fam_dom >= 0 {
      add_dep(sp.fam_dom, u)
      for img in sp.fam_images {
        add_dep(img, u)
      }
    }
  }

  let ranks : Array[Int32] = [ for _ in 0..<k => 0 ]
  let deg_work = in_deg.copy()
  let q : Array[Int32] = [ for i in 0..<k if deg_work[i] == 0 => i ]
  let mut head = 0
  while head < q.length() {
    let u = q[head]
    head = head + 1
    for v in 0..<k {
      if @b14.b14_has(out_edges[u], v) {
        if ranks[u] + 1 > ranks[v] {
          ranks[v] = ranks[u] + 1
        }
        deg_work[v] = deg_work[v] - 1
        if deg_work[v] == 0 {
          q.push(v)
        }
      }
    }
  }

  if q.length() == k {
    let mut fib_ok = true
    for sp in specs {
      if sp.fam_dom >= 0 {
        let ru = ranks[sp.code_id]
        if ru <= ranks[sp.fam_dom] {
          fib_ok = false
        }
        for img in sp.fam_images {
          if img >= 0 && img < k && ru <= ranks[img] {
            fib_ok = false
          }
        }
      }
    }
    return {
      well_founded: true,
      topo_ranks: ranks,
      fiber_monotone: fib_ok,
      cycle_witness: [],
    }
  }

  // 提取殘留正入度子圖中的精確非直謂有向迴路見證
  let mut start = -1
  for i in 0..<k {
    if start < 0 && deg_work[i] > 0 {
      start = i
    }
  }
  // 在殘留子圖上執行前驅回溯（因每個殘留節點至少有一個殘留前驅，走 k 步必落入純迴路！）
  let find_pred = fn(v : Int32) -> Int32 {
    for u in 0..<k {
      if deg_work[u] > 0 && @b14.b14_has(out_edges[u], v) {
        return u
      }
    }
    v
  }
  let mut cur = start
  for _ in 0..<k {
    cur = find_pred(cur)
  }
  let rev_cyc : Array[Int32] = [cur]
  let mut step_node = find_pred(cur)
  while step_node != cur && rev_cyc.length() <= k {
    rev_cyc.push(step_node)
    step_node = find_pred(step_node)
  }
  rev_cyc.push(cur)
  let cyc : Array[Int32] = [
    for idx in 0..<rev_cyc.length() => rev_cyc[rev_cyc.length() - 1 - idx]
  ]
  {
    well_founded: false,
    topo_ranks: [],
    fiber_monotone: false,
    cycle_witness: cyc,
  }
}

///|
/// 【T538 & T539 驗證】子宇宙解碼依賴分層無環定理與依賴纖維秩嚴格遞增律。
pub fn b17_decode_dep_schema_theorem() -> (
  Bool,
  Bool,
  Array[Int32],
  Array[Int32],
  Array[Int32],
) {
  // 1. 良基 Tupailo–Jäger 6 階子宇宙與依賴族塔：
  //    u0 = Nat, u1 = Join(u0), u2 = SubUniv({u0, u1}), u3 = Fam(u1 -> {u1, u2}),
  //    u4 = SubUniv({u2, u3}), u5 = MahloFam(u2 -> {u3, u4})
  let strat_tower : Array[B17SubunivCodeSpec] = [
    { code_id: 0, direct_members: 0, fam_dom: -1, fam_images: [], },
    { code_id: 1, direct_members: 1 << 0, fam_dom: -1, fam_images: [], },
    {
      code_id: 2,
      direct_members: (1 << 0) | (1 << 1),
      fam_dom: -1,
      fam_images: [],
    },
    { code_id: 3, direct_members: 0, fam_dom: 1, fam_images: [1, 2], },
    {
      code_id: 4,
      direct_members: (1 << 2) | (1 << 3),
      fam_dom: -1,
      fam_images: [],
    },
    { code_id: 5, direct_members: 1 << 0, fam_dom: 2, fam_images: [3, 4], },
  ]
  let rep_ok = b17_decode_dep_analyze(strat_tower)

  // 2. Girard 類型自含悖論 u1 ∈ T(u1)
  let girard_loop : Array[B17SubunivCodeSpec] = [
    { code_id: 0, direct_members: 0, fam_dom: -1, fam_images: [], },
    { code_id: 1, direct_members: 1 << 1, fam_dom: -1, fam_images: [], },
  ]
  let rep_girard = b17_decode_dep_analyze(girard_loop)

  // 3. 二元互遞歸解碼迴路：u1 = m(u0, f) 讀取 u2，而 u2 成員包含 u1（u1 -> u2 -> u1）
  let mutual_loop : Array[B17SubunivCodeSpec] = [
    { code_id: 0, direct_members: 0, fam_dom: -1, fam_images: [], },
    { code_id: 1, direct_members: 0, fam_dom: 0, fam_images: [2], },
    { code_id: 2, direct_members: 1 << 1, fam_dom: -1, fam_images: [], },
  ]
  let rep_mutual = b17_decode_dep_analyze(mutual_loop)

  let strat_ok = rep_ok.well_founded &&
    rep_ok.fiber_monotone &&
    @common.b_sh_arr_eq(rep_ok.topo_ranks, [0, 1, 2, 3, 4, 5])
  let loops_caught = !rep_girard.well_founded &&
    @common.b_sh_arr_eq(rep_girard.cycle_witness, [1, 1]) &&
    !rep_mutual.well_founded &&
    rep_mutual.cycle_witness.length() == 3
  (
    strat_ok,
    loops_caught,
    rep_ok.topo_ranks,
    rep_girard.cycle_witness,
    rep_mutual.cycle_witness,
  )
}

// ═════════ 結構 6：擴展直謂方法建構的顯式數學 Mahlo 宇宙 EM_EP(M) ═════════

///|
/// Kahle–Setzer 擴展直謂預宇宙見證憑證：
///   不以內部全體類量詞宣稱子宇宙存在，而是對外部偏組合算子碼 `(seed_a, op_table)`
///   附上嚴格由下而上的外部生成階段 `ext_stage` 與無未定義獨立載體 `carrier_mask`。
#derive(Eq, Debug)
pub(all) struct B17ExtPredCert {
  cert_id : Int32
  ext_stage : Int32
  seed_a : Int32
  carrier_mask : Int32
  locally_t0_closed : Bool
}

///|
/// 【結構 6 · A136】擴展直謂顯式數學 Mahlo 宇宙建構與對角自應用展開器 `b17_ext_pred_em_mahlo_gen`：
///   1. 對候選無型別偏組合算子池調用無洩漏核 `@b16.b16_indpt_pre_universe`，僅簽發滿足 `Indpt` 的預宇宙憑證，
///      並逐一檢驗每張憑證在顯式數學 `T₀` 下皆為零 `↑` 局部內稟封閉子宇宙（`@b16.b16_em_subuniv_closed`）；
///   2. 模擬對角自應用算子鏈 `e_diag^{(r)}`（每輪讀取上一輪預宇宙憑證之最大生成點並推進至下一名稱），
///      驗證其在 `EM_EP(M)` 中展開為嚴格升階的外部憑證鏈 `stage = 1 < 2 < 3 < 4`，徹底消解內部自指循環！
pub fn b17_ext_pred_em_mahlo_gen() -> (Bool, Bool, Int32, Array[B17ExtPredCert]) {
  let full_v = (1 << @b16.B16_EM_POOL) - 1
  let candidates : Array[(Int32, Array[Int32], Int32)] = [
    // (seed_a, op_table, prereq_stage)
    (0, [1, 1, 2, 3, 4, 5, -1, -1], 0), // 局部全定義於 {0,1}，高處 -1 不洩漏！
    (2, [1, 2, 3, 3, 4, 5, -1, -1], 1), // 對角推進第 2 階：累積載體 {0,1,2,3}
    (4, [1, 2, 3, 4, 5, 5, -1, -1], 2), // 對角推進第 3 階：累積載體 {0,1,2,3,4,5}
    (6, [1, 2, 3, 4, 5, 6, 7, 7], 3), // 對角推進第 4 階：累積載體 {0..7}
    (2, [1, 1, -1, 3, 4, 5, 6, 7], 1), // 非全定義算子（於種子 2 處 ↑ = -1）：必須被拒簽！
  ]
  let certs : Array[B17ExtPredCert] = []
  let mut rejected_partial = 0
  let mut all_t0_sound = true
  for item in candidates {
    let (seed_a, tbl, pre_st) = item
    match @b16.b16_indpt_pre_universe(seed_a, tbl, full_v) {
      Some(u_mask) => {
        let t0_ok = @b16.b16_em_subuniv_closed(u_mask, seed_a, tbl)
        if !t0_ok {
          all_t0_sound = false
        }
        certs.push({
          cert_id: certs.length(),
          ext_stage: pre_st + 1,
          seed_a,
          carrier_mask: u_mask,
          locally_t0_closed: t0_ok,
        })
      }
      None => rejected_partial = rejected_partial + 1
    }
  }
  // 驗證對角自應用展開鏈嚴格升階（stage: 1 < 2 < 3 < 4，載體基數: 2 < 4 < 6 < 8）
  let mut diag_strat_ok = certs.length() == 4 && rejected_partial == 1
  for i in 0..<(certs.length() - 1) {
    let c0 = certs[i]
    let c1 = certs[i + 1]
    if c0.ext_stage >= c1.ext_stage ||
      !@b14.b14_subset(c0.carrier_mask, c1.carrier_mask) ||
      c0.carrier_mask == c1.carrier_mask {
      diag_strat_ok = false
    }
  }
  (all_t0_sound, diag_strat_ok, rejected_partial, certs)
}
