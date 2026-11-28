///|
/// pi_mahlo_resolve.mbt — 批次十七·模組 4：**Π_n-反射宇宙向遞歸 Mahlo 運算迭代的歸約、Π_n-反射宇宙的分枝遞歸 Mahlo 消解**
/// （對應結構 8、10；定理 T542–T546；演算法與生成器 A137–A139）。
///
/// 核心設計與推導定理：
///   1. 【結構 8 · Π_n-反射宇宙向遞歸 Mahlo 運算迭代的歸約】不經由一階語法真值，純由高階駐留算子疊代建構
///      Jäger–Strahm–Rathjen 遞歸 Mahlo 算子塔 `𝔐_1, 𝔐_2, 𝔐_3, 𝔐_4`，證明其與可構成層 `L_α ⊨ Π_n-Refl`
///      及 Bagaria 衍生拓撲 `d_n(V)` 逐位元三方全等（T542, A137–A138），並證明 `𝔐_3(V)` 吸收極大 Mahlo 且嚴格超越
///      單純對角 Mahlo `M^Δ(Reg)`（節點 `8 ∈ M^Δ \ 𝔐_3`）（T543）。
///   2. 【結構 10 · Π_n-反射宇宙的分枝遞歸 Mahlo 消解】實作分枝遞歸 Mahlo 消解樹生成器 `b17_branch_mahlo_resolve`（A139）：
///      於 `n = 2` 生成線性單鏈消解，於 `n ≥ 3` 展開橫跨 `(n-1)`-駐留核內全體獨立前驅反射點的分枝消解樹並計算
///      Kleene–Brouwer 樹秩，當目標不具備 `Π_n`-反射性（如對角 Mahlo 點 `8` 對 `n = 3`）時精確回傳阻斷閉集反策略（T544–T546）。

// ═════════ 結構 8：Π_n-反射宇宙向高階遞歸 Mahlo 運算迭代的歸約 ═════════

///|
/// 【結構 8 · A137】第 `n` 階遞歸 Mahlo 宇宙算子 `𝔐_n(X)`（`n ≥ 1`）：
///   * `n = 1`：`X ∩ { α ∈ Reg : R_1[α] ≠ ∅ }`（可容許宇宙基底）；
///   * `n = k + 1`：`{ α ∈ 𝔐_k(V) : ∀C ∈ ClubBasis_k(α), (X ∩ 𝔐_k(V) ∩ C) ≠ ∅ }`，
///     即目標宇宙 `α` 必須將 `X` 連同第 `k` 階 Mahlo 宇宙結構同步駐留反射至每個 `k`-閉無界切片中！
pub fn b17_pi_mahlo_op(fr : B17ReflFrame, n : Int32, x_mask : Int32) -> Int32 {
  if n <= 0 || n >= fr.r_kernels.length() {
    return 0
  }
  let full = (1 << fr.n) - 1
  if n == 1 {
    return for a in 0..<fr.n; acc = 0 {
      if @b14.b14_has(x_mask, a) &&
        @b14.b14_has(fr.reg_mask, a) &&
        fr.r_kernels[1][a] != 0 {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
  }
  let prev_univ = b17_pi_mahlo_op(fr, n - 1, full)
  let rk_minus_1 = fr.r_kernels[n - 1]
  for a in 0..<fr.n; out = 0 {
    if !@b14.b14_has(prev_univ, a) {
      continue out
    }
    let min_k_club = rk_minus_1[a]
    if min_k_club == 0 {
      continue out
    }
    // 測試 k-閉集基底（最小 k-閉核 min_k_club 與整個前段 [0, a)）上的同步反射
    let prefix_club = b17_below_mask(full, a)
    let hit_min = (x_mask & prev_univ & min_k_club) != 0
    let hit_pre = (x_mask & prev_univ & prefix_club) != 0
    if hit_min && hit_pre {
      continue out | (1 << a)
    } else {
      continue out
    }
  } nobreak {
    out
  }
}

///|
/// 【結構 8 · A138】`Π_n`-反射向遞歸 Mahlo 鏈的逐步歸約軌跡提取器：
///   由頂點 `alpha` 與階數 `n` 出發，逐層展開 `[α_n, α_{n-1}, …, α_1]`，其中每一步 `α_{k-1} ∈ 𝔐_{k-1}(V) ∩ R_{k-1}[α_k]`。
pub fn b17_pi_to_mahlo_trace(
  fr : B17ReflFrame,
  alpha : Int32,
  n : Int32,
) -> Array[Int32] {
  let full = (1 << fr.n) - 1
  if !@b14.b14_has(b17_pi_mahlo_op(fr, n, full), alpha) {
    return []
  }
  let trace : Array[Int32] = [alpha]
  let mut cur = alpha
  let mut lvl = n
  while lvl >= 2 {
    let target_pool = b17_pi_mahlo_op(fr, lvl - 1, full) &
      fr.r_kernels[lvl - 1][cur]
    let elems = b17_mask_elems(fr.n, target_pool)
    if elems.length() == 0 {
      return []
    }
    cur = elems[0]
    trace.push(cur)
    lvl = lvl - 1
  }
  trace
}

///|
/// 【T542 & T543 驗證】`Π_n`-反射宇宙向遞歸 Mahlo 迭代歸約全等定理、與對角 Mahlo 嚴格超越分離律：
///   回傳 `(三方逐位元全等 V_12 + V_17, 嚴格超越對角 Mahlo 見證成立, [|𝔐_1|, |𝔐_2|, |𝔐_3|, |𝔐_4(V_17)|], 歸約軌跡)`。
pub fn b17_pi_mahlo_reduction_theorem(
  fr : B17ReflFrame,
) -> (Bool, Bool, Array[Int32], Array[Int32]) {
  let full12 = (1 << fr.n) - 1
  let mut tri_equiv_ok = true
  for n in 1..<=4 {
    let m_op = b17_pi_mahlo_op(fr, n, full12)
    let d_op = b17_derived_op(fr, n, full12)
    let l_mask = for a in 0..<fr.n; acc = 0 {
      if b17_is_pi_n_reflecting(fr, a, n) {
        continue acc | (1 << a)
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
    if m_op != d_op || m_op != l_mask {
      tri_equiv_ok = false
    }
  }
  // 於 V_17 極值骨架上同步驗證 n = 4（Π_4-反射 = 𝔐_4 = d_4 = {16}）！
  let dy17 = b17_dyadic_refl_frame(17, 4)
  let full17 = (1 << 17) - 1
  let m4_17 = b17_pi_mahlo_op(dy17, 4, full17)
  let d4_17 = b17_derived_op(dy17, 4, full17)
  if m4_17 != 1 << 16 || d4_17 != 1 << 16 {
    tri_equiv_ok = false
  }

  // T543：檢驗 Π_3-反射宇宙 𝔐_3(V) = {10, 11} 與對角 Mahlo M^Δ(Reg) = {8, 10} 及極大 Mahlo M^great(Reg) = {10, 11} 的關係：
  //   1. 節點 8 ∈ M^Δ(Reg) 但 8 ∉ 𝔐_3(V)（單純對角 Mahlo 不足以蘊含 Π_3-反射！）；
  //   2. 每個 α ∈ 𝔐_3(V) 皆把 M^Δ(Reg) 駐留反射至下方（𝔐_3(V) == M^great(Reg) = {10, 11}）！
  let m3_12 = b17_pi_mahlo_op(fr, 3, full12)
  let m_diag = b17_diag_mahlo_op(fr, fr.reg_mask)
  let m_great = b17_greatly_mahlo_op(fr, fr.reg_mask)
  let sep_diag_ok = @b14.b14_has(m_diag, 8) &&
    !@b14.b14_has(m3_12, 8) &&
    m3_12 == m_great
  let trace_10 = b17_pi_to_mahlo_trace(fr, 10, 3)
  let pops : Array[Int32] = [
    @b14.b14_popcount(b17_pi_mahlo_op(fr, 1, full12)),
    @b14.b14_popcount(b17_pi_mahlo_op(fr, 2, full12)),
    @b14.b14_popcount(m3_12),
    @b14.b14_popcount(m4_17),
  ]
  (
    tri_equiv_ok && @common.b_sh_arr_eq(trace_10, [10, 4, 2]),
    sep_diag_ok,
    pops,
    trace_10,
  )
}

// ═════════ 結構 10：Π_n-反射宇宙的分枝遞歸 Mahlo 消解 ═════════

///|
/// 分枝遞歸 Mahlo 消解樹節點：
///   * `alpha`    ：當前宇宙節點
///   * `pi_level` ：待消解之 `Π_n` 反射階數（`n ≥ 1`）
///   * `kb_rank`  ：Kleene–Brouwer 良基樹秩（葉節點為 `1`，內部節點為 `1 + ∑ child.kb_rank`）
///   * `branches` ：各分枝 `(挑戰閉集遮罩, 反射見證 β < α, 子消解樹)`
#derive(Eq, Debug)
pub(all) struct B17BranchResolveTree {
  alpha : Int32
  pi_level : Int32
  kb_rank : Int32
  branches : Array[(Int32, Int32, B17BranchResolveTree)]
}

///|
/// 分枝遞歸 Mahlo 消解結果：`ResSolved(tree)` 或附帶阻斷閉集反策略之 `ResBlocked(alpha, pi_level, blocking_club)`。
#derive(Eq, Debug)
pub(all) enum B17ResolveOutcome {
  ResSolved(B17BranchResolveTree)
  ResBlocked(Int32, Int32, Int32)
}

///|
/// 【結構 10 · A139】`Π_n`-反射宇宙的分枝遞歸 Mahlo 消解器 `b17_branch_mahlo_resolve`：
///   * `n == 1`：檢驗可容許基底 `α ∈ 𝔐_1(V)`，成功則回傳葉節點 `kb_rank = 1`；
///   * `n == 2`（線性 Mahlo 消解）：取最小正則反射點 `β_0 = min(𝔐_1(V) ∩ R_1[α])` 建立單分枝鏈；
///   * `n >= 3`（分枝遞歸 Mahlo 消解）：面對高階量詞交替，枚舉 `R_{n-1}[α] ∩ 𝔐_{n-1}(V)` 中的前段反射候選點
///     （最多取前 4 個獨立分枝見證，各自對應剔除其餘候選之緊緻挑戰閉集切片），遞迴建構完整分枝消解樹！
///     若 `R_{n-1}[α] ∩ 𝔐_{n-1}(V) = ∅`，立即回傳阻斷 `(n-1)`-閉集 `R_{n-1}[α]` 作為不可消解之反模型見證。
pub fn b17_branch_mahlo_resolve(
  fr : B17ReflFrame,
  alpha : Int32,
  n : Int32,
) -> B17ResolveOutcome {
  let full = (1 << fr.n) - 1
  if alpha <= 0 || alpha >= fr.n || n <= 0 || n >= fr.r_kernels.length() {
    return ResBlocked(alpha, n, 0)
  }
  if n == 1 {
    if @b14.b14_has(b17_pi_mahlo_op(fr, 1, full), alpha) {
      return ResSolved({ alpha, pi_level: 1, kb_rank: 1, branches: [], })
    } else {
      return ResBlocked(alpha, 1, fr.r_kernels[1][alpha])
    }
  }
  let rk_m1 = fr.r_kernels[n - 1][alpha]
  let lower_univ = b17_pi_mahlo_op(fr, n - 1, full)
  let cands = b17_mask_elems(fr.n, rk_m1 & lower_univ)
  if cands.length() == 0 {
    return ResBlocked(alpha, n, rk_m1)
  }
  // n == 2 只需單一最小見證（線性消解）；n >= 3 必須同時應對多個挑戰分枝（最多展開前 4 枚獨立見證）
  let limit_br = if n == 2 {
    1
  } else if cands.length() > 4 {
    4
  } else {
    cands.length()
  }
  let brs : Array[(Int32, Int32, B17BranchResolveTree)] = []
  let mut rank_sum = 1
  for i in 0..<limit_br {
    let beta = cands[i]
    match b17_branch_mahlo_resolve(fr, beta, n - 1) {
      ResSolved(sub) => {
        let challenge_slice = rk_m1 | (1 << beta)
        brs.push((challenge_slice, beta, sub))
        rank_sum = rank_sum + sub.kb_rank
      }
      ResBlocked(ba, bn, bc) => return ResBlocked(ba, bn, bc)
    }
  }
  ResSolved({ alpha, pi_level: n, kb_rank: rank_sum, branches: brs, })
}

///|
/// 遞迴檢驗分枝消解樹的所有根至葉路徑皆嚴格雙重遞降（`α` 嚴格遞減且 `pi_level` 嚴格遞減），並回傳最大分枝度。
fn b17_verify_resolve_tree(tree : B17BranchResolveTree) -> (Bool, Int32) {
  if tree.pi_level == 1 {
    return (tree.branches.length() == 0 && tree.kb_rank == 1, 0)
  }
  if tree.branches.length() == 0 {
    return (false, 0)
  }
  let mut max_deg = tree.branches.length()
  let mut sum_rk = 1
  let mut all_ok = true
  for entry in tree.branches {
    let (c_mask, beta, sub) = entry
    if beta < 0 ||
      beta >= tree.alpha ||
      sub.alpha != beta ||
      sub.pi_level != tree.pi_level - 1 ||
      !@b14.b14_has(c_mask, beta) {
      all_ok = false
    }
    let (sub_ok, sub_deg) = b17_verify_resolve_tree(sub)
    if !sub_ok {
      all_ok = false
    }
    if sub_deg > max_deg {
      max_deg = sub_deg
    }
    sum_rk = sum_rk + sub.kb_rank
  }
  (all_ok && sum_rk == tree.kb_rank, max_deg)
}

///|
/// 【T544–T546 驗證】分枝遞歸 Mahlo 消解完備性、線性 vs 真分枝二分律與雙重嚴格遞降定理：
///   回傳 `(完備與可靠全等, 線性n=2 vs 真分枝n=3..4 二分成立, 對角Mahlo點8精確阻斷見證, [kb_rk(n=2), kb_rk(n=3), kb_rk(n=4)])`。
pub fn b17_branch_mahlo_theorem(
  fr : B17ReflFrame,
) -> (Bool, Bool, Bool, Array[Int32]) {
  let full12 = (1 << fr.n) - 1
  let mut sound_complete_ok = true
  for n in 1..<=4 {
    let mn = b17_pi_mahlo_op(fr, n, full12)
    for a in 0..<fr.n {
      let in_mn = @b14.b14_has(mn, a)
      match b17_branch_mahlo_resolve(fr, a, n) {
        ResSolved(t) => {
          let (wf_t, _) = b17_verify_resolve_tree(t)
          if !in_mn || !wf_t {
            sound_complete_ok = false
          }
        }
        ResBlocked(_, _, blk_c) =>
          if in_mn {
            sound_complete_ok = false
          } else if a > 0 &&
            n >= 2 &&
            (blk_c & b17_pi_mahlo_op(fr, n - 1, full12)) != 0 {
            sound_complete_ok = false
          }
      }
    }
  }

  // 線性 (n=2 於 α=4) vs 真分枝 (n=3 於 α=10，分枝至 β=4 與 β=5；n=4 於 V_18 之 α=17，分枝至 β=8 與 β=9)
  let dy18 = b17_dyadic_refl_frame(18, 4)
  let mut rk2 = 0
  let mut deg2 = 0
  if b17_branch_mahlo_resolve(fr, 4, 2) is ResSolved(t2) {
    let (ok2, d2) = b17_verify_resolve_tree(t2)
    if ok2 {
      rk2 = t2.kb_rank
      deg2 = d2
    }
  }
  let mut rk3 = 0
  let mut deg3 = 0
  if b17_branch_mahlo_resolve(fr, 10, 3) is ResSolved(t3) {
    let (ok3, d3) = b17_verify_resolve_tree(t3)
    if ok3 {
      rk3 = t3.kb_rank
      deg3 = d3
    }
  }
  let mut rk4 = 0
  let mut deg4 = 0
  if b17_branch_mahlo_resolve(dy18, 17, 4) is ResSolved(t4) {
    let (ok4, d4) = b17_verify_resolve_tree(t4)
    if ok4 {
      rk4 = t4.kb_rank
      deg4 = d4
    }
  }
  let dichotomy_ok = deg2 == 1 &&
    deg3 >= 2 &&
    deg4 >= 2 &&
    rk2 < rk3 &&
    rk3 < rk4

  // 對角 Mahlo 點 α = 8 對 n = 3 消解失敗，並回傳精確阻斷 2-閉核 R_2[8] = {0,1,2,3}（與 𝔐_2 = {4,5,8..11} 不交！）
  let blocked_8_ok = match b17_branch_mahlo_resolve(fr, 8, 3) {
    ResBlocked(ba, bn, bc) =>
      ba == 8 &&
      bn == 3 &&
      bc == 15 &&
      (bc & b17_pi_mahlo_op(fr, 2, full12)) == 0
    ResSolved(_) => false
  }
  (sound_complete_ok, dichotomy_ok, blocked_8_ok, [rk2, rk3, rk4])
}
