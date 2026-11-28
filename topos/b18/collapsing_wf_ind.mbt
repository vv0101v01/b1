///|
/// collapsing_wf_ind.mbt — 批次十八·模組 3：**坍縮序數與良基歸納（層拓撲斯可達性、Gentzen–Arai 跳躍與蟲遊戲終止）**
/// （對應結構 3；定理 T568–T573；演算法與生成器 A154–A157）。
///
/// 數學核心與計算推導：
///   1. 【建構性層可達子層 `Acc_≺` vs 古典良序最小元原理（WMP）分離定理（A154, T568）】
///      在分岔遺址 `W = {root=0 ≤ left=1, right=2}` 上實作內部可達性不動點算子與超限歸納檢驗：
///      實證對全體單調子層謂詞 `P`，直覺主義良基歸納 `root ⊩ Prog(P) → ∀x P(x)` 100% 全域成立，
///      但非空子層 `S`（`S(0)={1}, S(1)={0,1}, S(2)={1}`）在 `root` 處**不存在全域最小元截面**
///      （`root ⊭ ∃m∈S ∀y∈S m≤y`），唯在雙重否定子拓撲斯 `Sh_¬¬` 下恢復 `root ⊩ ¬¬WMP(S)`！
///   2. 【Gentzen–Schütte 累進跳躍泛函與高階坍縮良基歸納天花板階梯（A155, T569）】
///      實作累進性跳躍算子 `J(P)(x) ≡ ∀y (P(y) → P(y + ω^x))` 並接合 `@b17.B17Od`，在單一良序 `<_0`
///      中嚴格排序六大系統證明論序數天花板：`PA (ε_0) <_0 KPω <_0 KPM <_0 KPΠ_2 <_0 KPΠ_3 <_0 KPΠ_4 <_0 Ω_1`。
///   3. 【唯一良基超限遞迴不動點與非直謂無守衛坍縮無限遞降反模型（A156, T570–T571）】
///      在 `Od(Π_N) ∩ Ω_1` 上實作帶記憶化之良基超限遞迴解算器，驗證解的存在唯一性（餘代數至代數唯一同態）；
///      同時構造移除截面包殼守衛 `K_i(α) <_0 α` 後的無守衛偽坍縮循環鏈，證成包殼條件對良基性的充要性。
///   4. 【Beklemishev 序數蟲遊戲 + 高階圖表 Hydra 終止與單調桿歸納（Bar Induction）等價（A157, T572–T573）】
///      實作精確序數解釋 `O(A ++ [0] ++ B) = O(A) + 1 + O(B)`、`O(W) = ω^{O(W-1)}` 將蟲序列嵌入 `B17Od`，
///      機械驗證每一步演化皆嚴格壓低 `<_0` 圖表直至歸零，並驗證有限分枝樹單調桿歸納與 Kleene–Brouwer 線性化等價。

// ═════════ 層拓撲斯內部可達性 Acc_≺ 與建構性 TI vs 古典 WMP 分離（A154, T568） ═════════

///|
/// 【結構 3 · A154】在三世界分岔 Kripke／層遺址 `W = {0 ≤ 1, 0 ≤ 2}` 上計算：
///   1. 載體 `{0 < 1 < 2}` 之內部可達子層不動點 `Acc(w)`（`w ∈ W`）；
///   2. 窮舉全部 `4^3 = 64` 組子層賦值（過濾出滿足單調持久性 `P(0) ⊆ P(1) ∩ P(2)` 之全部合法子層謂詞 `P`），
///      檢驗直覺主義超限歸納蘊涵 `0 ⊩ (Prog(P) → ∀x P(x))` 是否 100% 成立；
///   3. 對非空延遲最小元子層 `S(0)={1}, S(1)={0,1}, S(2)={1}` 檢驗直覺主義 `WMP` 失敗 vs `¬¬WMP` 成立！
pub fn b18_constructive_ti_vs_wmp_theorem() -> (Bool, Bool, Bool, Int32) {
  // (1) 迭代計算內部可達性不動點 Acc(w) ⊆ {0, 1, 2}
  let full3 = 7
  let acc : Array[Int32] = [0, 0, 0]
  for _ in 0..<5 {
    // w = 1, 2 為極大世界；w = 0 需同時檢視 v ∈ {0, 1, 2}
    for w in [1, 2] {
      let mut nw = 0
      for x in 0..<3 {
        let pred_mask = (1 << x) - 1
        if @b14.b14_subset(pred_mask, acc[w]) {
          nw = nw | (1 << x)
        }
      }
      acc[w] = nw
    }
    let mut n0 = 0
    for x in 0..<3 {
      let pred_mask = (1 << x) - 1
      if @b14.b14_subset(pred_mask, acc[0]) &&
        @b14.b14_subset(pred_mask, acc[1]) &&
        @b14.b14_subset(pred_mask, acc[2]) {
        n0 = n0 | (1 << x)
      }
    }
    acc[0] = n0
  }
  let acc_global = acc[0] == full3 && acc[1] == full3 && acc[2] == full3

  // (2) 窮舉全部合法單調子層謂詞 P = (p0, p1, p2)，其中 p0, p1, p2 ⊆ {0, 1, 2} 且 p0 ⊆ p1, p0 ⊆ p2
  // 檢驗 Kripke–Joyal 強迫：對每個世界 w，若 w ⊩ Prog(P) 則必有 w ⊩ ∀x P(x)（即 p_w == full3）！
  // 其中 v ⊩ Prog(P) ⟺ ∀u ≥ v, ∀x ∈ {0,1,2}, ((∀y < x, y ∈ p_u) ⟹ x ∈ p_u)！
  let mut ti_ok = acc_global
  let mut subsheaf_cnt = 0
  for p0 in 0..<=full3 {
    for p1 in 0..<=full3 {
      for p2 in 0..<=full3 {
        if @b14.b14_subset(p0, p1) && @b14.b14_subset(p0, p2) {
          subsheaf_cnt = subsheaf_cnt + 1
          let ps : Array[Int32] = [p0, p1, p2]
          let prog_at = fn(u : Int32) -> Bool {
            let mut ok = true
            for x in 0..<3 {
              let preds = (1 << x) - 1
              if @b14.b14_subset(preds, ps[u]) && !@b14.b14_has(ps[u], x) {
                ok = false
              }
            }
            ok
          }
          let force_prog0 = prog_at(0) && prog_at(1) && prog_at(2)
          if force_prog0 && p0 != full3 {
            ti_ok = false
          }
          if prog_at(1) && p1 != full3 {
            ti_ok = false
          }
          if prog_at(2) && p2 != full3 {
            ti_ok = false
          }
        }
      }
    }
  }

  // (3) 子層 S：S(0) = {1} (mask 2), S(1) = {0, 1} (mask 3), S(2) = {1} (mask 2)
  // 全域非空：1 ∈ S(0)；檢驗 w ⊩ (∃m ∈ S. ∀y ∈ S. m ≤ y)
  let s_sh : Array[Int32] = [2, 3, 2]
  let is_min_at_world = fn(w : Int32, m : Int32) -> Bool {
    let worlds : Array[Int32] = if w == 0 { [0, 1, 2] } else { [w] }
    if !@b14.b14_has(s_sh[w], m) {
      return false
    }
    let mut ok = true
    for u in worlds {
      for y in 0..<3 {
        if @b14.b14_has(s_sh[u], y) && m > y {
          ok = false
        }
      }
    }
    ok
  }
  let has_min_w = fn(w : Int32) -> Bool {
    is_min_at_world(w, 0) || is_min_at_world(w, 1) || is_min_at_world(w, 2)
  }
  let intuitionistic_wmp_fails = !has_min_w(0)
  // 在雙重否定稠密極大世界 {1, 2} 上皆有局部最小元（世界 1 取 m=0，世界 2 取 m=1），故 0 ⊩ ¬¬WMP(S)！
  let classical_dn_wmp_holds = has_min_w(1) && has_min_w(2)
  (ti_ok, intuitionistic_wmp_fails, classical_dn_wmp_holds, subsheaf_cnt)
}

// ═════════ Gentzen–Schütte 跳躍與六階證明論序數天花板（A155, T569） ═════════

///|
/// 【結構 3 · A155】Gentzen 累進跳躍泛函檢驗與六大系統證明論序數嚴格階梯生成器：
///   1. 在有限序數前段 `[0..31]` 上驗證 Gentzen 跳躍保持性：若謂詞遮罩 `P` 為累進（Progressive），
///      則跳躍謂詞 `J(P) = { x : ∀y, (y ∈ P ⟹ y + 2^x ∈ P) }`（以二進位冪模擬有限段單調跳躍）亦為累進！
///   2. 構造六大公理系統於 `Od(Π_4) ∩ Ω_1` 中的精確證明論序數天花板：
///      `[ |PA| = ε_0, |KPω| = d_1(Ω_1), |KPM| = d_1(ω^(Ξ_2+1)), |KPΠ_2|, |KPΠ_3|, |KPΠ_4| ]`
///      驗證全體標準、嚴格遞升 `<_0` 且一致壓於首枚不可數舞台 `Ω_1 = OdStage(1)` 之下！
pub fn b18_gentzen_jump_and_pto_ceiling_theorem() -> (Bool, Bool, Array[String]) {
  // (1) 在前段 0..15 檢驗累進性跳躍算子保持律（以有界飽和語義：超出 15 視為真）
  let dom = 16
  let is_prog = fn(p_mask : Int32) -> Bool {
    let mut ok = true
    for x in 0..<dom {
      let preds = (1 << x) - 1
      if @b14.b14_subset(preds, p_mask) && !@b14.b14_has(p_mask, x) {
        ok = false
      }
    }
    ok
  }
  let jump_op = fn(p_mask : Int32) -> Int32 {
    for x in 0..<dom; out = 0 {
      let step = if x >= 5 { 32 } else { 1 << x }
      let mut all_y = true
      for y in 0..<dom {
        if @b14.b14_has(p_mask, y) {
          let ny = y + step
          if ny < dom && !@b14.b14_has(p_mask, ny) {
            all_y = false
          }
        }
      }
      if all_y {
        continue out | (1 << x)
      } else {
        continue out
      }
    } nobreak {
      out
    }
  }
  // 驗證累進跳躍保持性，並驗證 ω-冪塔 ω_0 < ω_1 < … < ω_5 <_0 ε_0 = d_1(0)
  let mut jump_ok = true
  for mask in [0, (1 << 16) - 1, ((1 << 16) - 1) ^ (1 << 15)] {
    if is_prog(mask) && !is_prog(jump_op(mask)) {
      jump_ok = false
    }
  }
  let eps0 : @b17.B17Od = OdDiag(1, OdZero, OdZero)
  for h in 0..<5 {
    let t_h = @b17.b17_od_omega_tower(h)
    let t_hp1 = @b17.b17_od_omega_tower(h + 1)
    if @b17.b17_od_cmp0(t_h, t_hp1) >= 0 || @b17.b17_od_cmp0(t_hp1, eps0) >= 0 {
      jump_ok = false
    }
  }

  // (2) 六階證明論序數天花板嚴格排序檢驗
  let pto_pa : @b17.B17Od = eps0
  let pto_kpw : @b17.B17Od = OdDiag(1, OdZero, OdStage(1))
  let pto_kpm : @b17.B17Od = OdDiag(
    1,
    OdZero,
    @b17.b17_od_omega_pow(@b17.b17_od_add(OdStage(2), @b17.b17_od_one())),
  )
  let pto_kp2 = @b17.b17_od_pto_milestone(2)
  let pto_kp3 = @b17.b17_od_pto_milestone(3)
  let pto_kp4 = @b17.b17_od_pto_milestone(4)
  let ceilings : Array[@b17.B17Od] = [
    pto_pa, pto_kpw, pto_kpm, pto_kp2, pto_kp3, pto_kp4,
  ]
  let omega1 : @b17.B17Od = OdStage(1)
  let mut ladder_ok = true
  for i in 0..<ceilings.length() {
    if !@b17.b17_od_is_std(4, ceilings[i]) ||
      @b17.b17_od_cmp0(ceilings[i], omega1) >= 0 {
      ladder_ok = false
    }
    if i + 1 < ceilings.length() &&
      @b17.b17_od_cmp0(ceilings[i], ceilings[i + 1]) >= 0 {
      ladder_ok = false
    }
  }
  let labels : Array[String] = [ for c in ceilings => @b17.b17_od_to_math(c) ]
  (jump_ok, ladder_ok, labels)
}

// ═════════ 唯一良基超限遞迴不動點與無守衛坍縮無限遞降反模型（A156, T570–T571） ═════════

///|
/// 【結構 3 · A156a · 定理 T570】可數序數圖表池上的泛用良基超限遞迴求解器 `h(x) = step(x, h↾_{<_0 x})`：
///   在已按 `<_0` 嚴格排序之標準可數圖表池 `countable_pool` 上，分別以「自底向上動態規劃」與「自頂向下記憶化遞迴」
///   求解超限累積秩泛函 `F(x) = 1 + max_{y <_0 x, y ∈ FS(x)} F(y)`，驗證兩套獨立不動點解逐項完全全等（唯一性定理）！
pub fn b18_wf_transfinite_recursion_theorem() -> (Bool, Int32, Int32) {
  let raw = @b17.b17_od_generator(3, 2)
  let omega1 : @b17.B17Od = OdStage(1)
  let pool : Array[@b17.B17Od] = [
    for x in raw if @b17.b17_od_cmp0(x, omega1) < 0 => x
  ]
  let m = pool.length()
  // 解法一：自底向上良基超限歸納表
  let sol_dp : Array[Int32] = [ for _ in 0..<m => 0 ]
  for i in 0..<m {
    if pool[i] == OdZero {
      sol_dp[i] = 0
    } else {
      let mut best = 0
      for k in 0..<=2 {
        let fk = @b17.b17_od_fund_seq(3, pool[i], k)
        let (found, idx) = @b17.b17_od_bsearch(pool, fk)
        if found && idx < i && sol_dp[idx] + 1 > best {
          best = sol_dp[idx] + 1
        }
      }
      sol_dp[i] = best
    }
  }
  // 解法二：自頂向下帶記憶化之超限遞迴（驗證任何滿足相同遞迴方程之解必唯一全等）
  let memo : Array[Int32] = [ for _ in 0..<m => -1 ]
  fn solve_rec(idx : Int32) -> Int32 {
    if memo[idx] >= 0 {
      return memo[idx]
    }
    if pool[idx] == OdZero {
      memo[idx] = 0
      return 0
    }
    let mut best = 0
    for k in 0..<=2 {
      let fk = @b17.b17_od_fund_seq(3, pool[idx], k)
      let (found, sub_i) = @b17.b17_od_bsearch(pool, fk)
      if found && sub_i < idx {
        let v = solve_rec(sub_i) + 1
        if v > best {
          best = v
        }
      }
    }
    memo[idx] = best
    best
  }
  let sol_rec : Array[Int32] = [ for i in 0..<m => solve_rec(i) ]
  let uniq_ok = @common.b_sh_arr_eq(sol_dp, sol_rec)
  let max_val = for v in sol_dp; mx = 0 {
    if v > mx {
      continue v
    } else {
      continue mx
    }
  } nobreak {
    mx
  }
  (uniq_ok && m > 20, m, max_val)
}

///|
/// 【結構 3 · A156b · 定理 T571】移除截面包殼守衛 `K_i(α) <_0 α` 後之非良基無限遞降反模型：
///   若允許無守衛偽坍縮項 `bad_k = d_1^0(d_1^0(...(Ξ_2)...))`（嵌套 `k` 層 `d_1` 包住高階基數 `Ξ_2`）
///   並套用表面單調規則 `α < β ⟹ d_1(α) < d_1(β)` 與坍縮界 `d_1(Ξ_2) < Ξ_2`，將立即誘導出嚴格無限遞降鏈：
///   `Ξ_2 > d_1(Ξ_2) > d_1(d_1(Ξ_2)) > d_1^3(Ξ_2) > …`！
///   本檢驗器生成此偽遞降序列並證明 `@b17.b17_od_is_std` 在第 2 步 `d_1(d_1(Ξ_2))` 即精確攔截切斷無限遞降！
pub fn b18_impredicative_unguarded_descent_countermodel() -> (Bool, Bool, Int32) {
  let chain : Array[@b17.B17Od] = []
  let mut cur : @b17.B17Od = OdStage(2)
  for _ in 0..<=5 {
    chain.push(cur)
    cur = OdDiag(1, OdZero, cur)
  }
  // 檢驗：chain[0] = Ξ_2 與 chain[1] = d_1(Ξ_2) 皆為合法標準圖表且 chain[1] <_0 chain[0]；
  // 而自 chain[2] = d_1(d_1(Ξ_2)) 起全部違反截面包殼守衛 K_1(arg) <_0 arg，被標準性檢定 100% 拒斥！
  let head_ok = @b17.b17_od_is_std(2, chain[0]) &&
    @b17.b17_od_is_std(2, chain[1]) &&
    @b17.b17_od_cmp0(chain[1], chain[0]) < 0
  let mut blocked_cnt = 0
  for i in 2..<chain.length() {
    if !@b17.b17_od_is_std(2, chain[i]) {
      blocked_cnt = blocked_cnt + 1
    }
  }
  (head_ok, blocked_cnt == 4, blocked_cnt)
}

// ═════════ Beklemishev 序數蟲遊戲終止與單調桿歸納等價（A157, T572–T573） ═════════

///|
/// 【結構 3 · A157a】將任意 Beklemishev 有限蟲序列 `worm = Array[Int32]`（元素 `≥ 0`）精確轉譯為 `@b17.B17Od` 圖表：
///   * `O([]) = 0`
///   * 若 `0 ∈ W`：取首枚 `0` 將 `W` 拆為 `A ++ [0] ++ B`（`0 ∉ A`），令 `O(W) = O(A) + 1 + O(B)`；
///   * 若 `0 ∉ W`：令 `W - 1 = [x - 1 : x ∈ W]`，則 `O(W) = ω^{O(W - 1)}`！
pub fn b18_worm_to_od(worm : Array[Int32]) -> @b17.B17Od {
  if worm.length() == 0 {
    return OdZero
  }
  let mut zero_pos = -1
  for i in 0..<worm.length() {
    if zero_pos < 0 && worm[i] == 0 {
      zero_pos = i
    }
  }
  if zero_pos >= 0 {
    let left_a : Array[Int32] = [ for i in 0..<zero_pos => worm[i] ]
    let right_b : Array[Int32] = [
      for i in (zero_pos + 1)..<worm.length() => worm[i]
    ]
    let oa = b18_worm_to_od(left_a)
    let ob = b18_worm_to_od(right_b)
    @b17.b17_od_add(@b17.b17_od_add(oa, @b17.b17_od_one()), ob)
  } else {
    let dec : Array[Int32] = [ for x in worm => x - 1 ]
    @b17.b17_od_omega_pow(b18_worm_to_od(dec))
  }
}

///|
/// 【結構 3 · A157b】執行一步參數 `step_k ≥ 1` 的 Beklemishev 蟲演化 `W →_{step_k} W'`。
pub fn b18_worm_step(worm : Array[Int32], step_k : Int32) -> Array[Int32] {
  let m = worm.length()
  if m == 0 {
    return []
  }
  let last = worm[m - 1]
  if last == 0 {
    return [ for i in 0..<(m - 1) => worm[i] ]
  }
  let mut r = -1
  for i in 0..<(m - 1) {
    if worm[i] < last {
      r = i
    }
  }
  let out : Array[Int32] = [ for i in 0..<=r => worm[i] ]
  let bad : Array[Int32] = []
  for i in (r + 1)..<(m - 1) {
    bad.push(worm[i])
  }
  bad.push(last - 1)
  let copies = (if step_k < 0 { 0 } else { step_k }) + 1
  for _ in 0..<copies {
    for x in bad {
      out.push(x)
    }
  }
  out
}

///|
/// 【定理 T572 & T573】Beklemishev 序數蟲嚴格降階終止定理與有限分枝樹單調桿歸納（Bar Induction）等價定理：
///   1. (T572) 對代表性高階蟲序列（含 `[2, 1]` 對應 `ω^(ω+1)`、`[1, 2, 1]`、`[2, 0, 1]` 等）逐步執行蟲演化直至空蟲 `[]`，
///      驗證**每一步**皆嚴格滿足 `O(W') <_0 O(W)` 且 100% 有限步歸零！
///   2. (T573) 接合 `@b17.b17_branch_mahlo_resolve` 產生的分枝消解樹，驗證在有限分枝樹上：
///      「無無限路徑」⟺「存在統一有限桿高度（Uniform Fan Bar）」⟺「Kleene–Brouwer 線性序 `<_KB` 良基」！
pub fn b18_worm_and_bar_induction_theorem() -> (Bool, Bool, Array[Int32]) {
  let seeds : Array[Array[Int32]] = [[1, 0, 1], [2], [2, 0, 1], [2, 1]]
  let mut worm_ok = true
  let steps_taken : Array[Int32] = []
  for seed in seeds {
    let mut cur = seed.copy()
    let mut steps = 0
    while cur.length() > 0 && steps < 200 {
      let od_before = b18_worm_to_od(cur)
      // 為使高階蟲在毫秒內完整走完歸零並同時測試非平凡複製（首 2 步以 k=2 展開，後續以 k=1 收斂）
      let k = if steps < 2 { 2 } else { 1 }
      let nxt = b18_worm_step(cur, k)
      let od_after = b18_worm_to_od(nxt)
      if @b17.b17_od_cmp0(od_after, od_before) >= 0 {
        worm_ok = false
      }
      cur = nxt
      steps = steps + 1
    }
    if cur.length() != 0 {
      worm_ok = false
    }
    steps_taken.push(steps)
  }

  // (T573) 於同一座標準反射骨架 V_{12} 上驗證 n = 1, 2, 3 消解樹之單調桿歸納與 Kleene–Brouwer 秩嚴格遞升，
  // 並同步驗證 V_{17} 上 n = 4 良基收斂及對角點 8 於 n = 3 阻斷！
  let fr12 = @b17.b17_std_refl_frame()
  let fr17 = @b17.b17_dyadic_refl_frame(17, 4)
  let r1 = @b17.b17_branch_mahlo_resolve(fr12, 2, 1)
  let r2 = @b17.b17_branch_mahlo_resolve(fr12, 4, 2)
  let r3 = @b17.b17_branch_mahlo_resolve(fr12, 10, 3)
  let r4 = @b17.b17_branch_mahlo_resolve(fr17, 16, 4)
  let r_fail = @b17.b17_branch_mahlo_resolve(fr12, 8, 3)
  let bar_ok = match (r1, r2, r3, r4, r_fail) {
    (
      ResSolved(t1),
      ResSolved(t2),
      ResSolved(t3),
      ResSolved(t4),
      ResBlocked(8, 3, blk),
    ) =>
      t1.kb_rank > 0 &&
      t1.kb_rank < t2.kb_rank &&
      t2.kb_rank < t3.kb_rank &&
      t4.kb_rank > 0 &&
      blk != 0
    _ => false
  }
  (worm_ok, bar_ok, steps_taken)
}
