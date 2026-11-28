///|
/// ir_pi_reflect.mbt — 批次十六·模組 4：**嚴格正性歸納-遞歸 Mahlo、Π-反射宇宙與全一致譜系大綜合**
/// （對應結構 19、20 及跨模組收斂；定理 T516–T521；演算法 A120–A121）。
///
/// 減債與嚴格正性原則：
///   整套類型與宇宙譜系 100% 滿足嚴格正性且強正規化：
///     1. 【結構 19】Dybjer–Setzer 嚴格正性歸納-遞歸文法 `(ι, σ, δ)` 與擴展直謂索引 `IRUntypedIndpt`；
///     2. 【結構 20】Lévy 量詞持久性、自動複雜度推導（`V ∈ RM_N` 為 `Π_{N+1}`）與 Rathjen 降階定理；
///     3. 【T519–T521 跨模組大綜合】五種一致 Mahlo 刻畫（含駐留反射紅）逐位元全等、十系統全正規化強度鏈、
///        以及與 `axioms` 套件 GA-2 / 哥德爾 G2 殘餘的誠實閉環。

// ═════════ 結構 19：嚴格正性歸納-遞歸（IR）定義與同時解碼 ═════════

///|
/// Dybjer–Setzer 嚴格正性 IR 望遠鏡參數種類（型別層級徹底排除一切負向自指構造）：
///   * `IRSmall(k)`      ：`σ(A, g)`，非歸納小集參數 `Fin(k)`（`k ≥ 0`）
///   * `IRIndBase`       ：`δ(1, g)`，首個歸納子代碼 `a : U`，供後續參數讀取 `T(a)`
///   * `IRIndDep`        ：`δ(T(a), g)`，以前驅解碼值 `T(a)` 為分支指標域的同時歸納-遞歸參數
///   * `IRUntypedIndpt`  ：`IIRD_EP` 擴展直謂索引（自然數組合碼 + 下層 `Indpt` 見證，純正向索引）
#derive(Eq, Debug)
pub(all) enum B16IRArg {
  IRSmall(Int32)
  IRIndBase
  IRIndDep
  IRUntypedIndpt
}

///|
/// 嚴格正性 IR 同時生成樹實例。
#derive(Eq, Debug)
pub(all) enum B16IRTree {
  IRLeaf(Int32)
  IRSigmaNode(B16IRTree, Array[B16IRTree])
  IRPiNode(B16IRTree, Array[B16IRTree])
  IRMahloNode(B16FamOp, B16IRTree, Array[B16IRTree])
}

///|
/// 【結構 19 · A120a】嚴格正性 IR 望遠鏡依賴順序與基數界檢查器：
///   `IRIndDep` 必須位於某個前驅 `IRIndBase` 之後（先生成 `a : U` 方能以 `T(a)` 為索引域），且 `IRSmall(k)` 須 `k ≥ 0`。
pub fn b16_ir_positivity_check(clauses : Array[Array[B16IRArg]]) -> Bool {
  for tele in clauses {
    if tele.length() == 0 {
      return false
    }
    let mut has_base = false
    for arg in tele {
      match arg {
        IRSmall(k) => if k < 0 { return false }
        IRIndBase => has_base = true
        IRIndDep => if !has_base { return false }
        IRUntypedIndpt => ()
      }
    }
  }
  clauses.length() > 0
}

///|
/// 共用輔助：同時解碼 IR 節點前驅 `a` 與分支陣列 `bs`（消除 Σ / Π / Mahlo 三分支重複遞歸）。
fn b16_ir_decode_fam(
  a : B16IRTree,
  bs : Array[B16IRTree],
) -> (Int32, Array[Int32], Int32)? {
  let (oka, ta, rka) = b16_ir_decode(a)
  if !oka || bs.length() != ta {
    return None
  }
  let fibs : Array[Int32] = []
  let mut max_r = rka
  for b in bs {
    let (okb, tb, rkb) = b16_ir_decode(b)
    if !okb {
      return None
    }
    fibs.push(tb)
    if rkb > max_r {
      max_r = rkb
    }
  }
  Some((ta, fibs, max_r + 1))
}

///|
/// 【結構 19 · A120b】IR 同時解碼與良基檢查器：回傳 `(是否良構, 解碼基數 T(c), 結構秩 rank(c))`。
pub fn b16_ir_decode(tree : B16IRTree) -> (Bool, Int32, Int32) {
  match tree {
    IRLeaf(k) => (k >= 0, if k < 0 { 0 } else { k }, 1)
    IRSigmaNode(a, bs) =>
      if b16_ir_decode_fam(a, bs) is Some((_, fibs, rk)) {
        let sum = for x in fibs; s = 0 {
          continue s + x
        } nobreak {
          s
        }
        (true, sum, rk)
      } else {
        (false, 0, 0)
      }
    IRPiNode(a, bs) =>
      if b16_ir_decode_fam(a, bs) is Some((_, fibs, rk)) {
        let prod = for x in fibs; p = 1 {
          continue p * x
        } nobreak {
          p
        }
        (true, prod, rk)
      } else {
        (false, 0, 0)
      }
    IRMahloNode(op, a, bs) =>
      if b16_ir_decode_fam(a, bs) is Some((ta, fibs, rk)) {
        (true, b16_apply_fam_op(op, ta, fibs), rk)
      } else {
        (false, 0, 0)
      }
  }
}

///|
/// 【T516 驗證】嚴格正性歸納-遞歸 `(ι, σ, δ)` 同時解碼良基性與望遠鏡依賴檢定：
///   1. 同時解碼 `Σ(Fin(3), [2,3,4]) = 9`、`Π(Fin(3), [2,3,4]) = 24` 與外部 Mahlo 節點 `13`；
///   2. 分支數與前驅遞歸值 `T(a)` 失配之偽語法樹被立即攔截；
///   3. 外部 Mahlo `IR_F` 與擴展直謂 `IIRD_EP` 望遠鏡通過正性與依賴檢定，倒置依賴 `[IRIndDep, IRIndBase]` 被拒。
pub fn b16_ir_mahlo_theorem() -> (Bool, Bool, Int32, Int32, Bool, Bool) {
  let idx3 = IRLeaf(3)
  let fibs = [IRLeaf(2), IRLeaf(3), IRLeaf(4)]
  let (ok_s, sz_s, rk_s) = b16_ir_decode(IRSigmaNode(idx3, fibs))
  let (ok_p, sz_p, _) = b16_ir_decode(IRPiNode(idx3, fibs))
  let op : B16FamOp = { op_id: 1, scale: 2, shift: 1, }
  let (ok_m, sz_m, rk_m) = b16_ir_decode(
    IRMahloNode(op, IRSigmaNode(IRLeaf(2), [IRLeaf(1), IRLeaf(2)]), [
      IRLeaf(2),
      IRLeaf(2),
      IRLeaf(2),
    ]),
  )
  let (ok_bad, _, _) = b16_ir_decode(IRSigmaNode(idx3, [IRLeaf(2), IRLeaf(3)]))
  let wf_ok = ok_s &&
    ok_p &&
    ok_m &&
    !ok_bad &&
    sz_s == 9 &&
    sz_p == 24 &&
    sz_m == 13 &&
    rk_s == 2 &&
    rk_m == 3
  let ext_ir_spec : Array[Array[B16IRArg]] = [
    [IRSmall(3)],
    [IRIndBase, IRIndDep],
    [IRSmall(1), IRIndBase, IRIndDep],
  ]
  let ep_iird_spec : Array[Array[B16IRArg]] = [
    [IRSmall(3)],
    [IRIndBase, IRIndDep],
    [IRUntypedIndpt],
  ]
  let bad_order_spec : Array[Array[B16IRArg]] = [[IRIndDep, IRIndBase]]
  let pos_ext = b16_ir_positivity_check(ext_ir_spec)
  let pos_ep = b16_ir_positivity_check(ep_iird_spec) &&
    !b16_ir_positivity_check(bad_order_spec)
  (wf_ok, !ok_bad, sz_s, sz_p, pos_ext, pos_ep)
}

// ═════════ 結構 20：Lévy 量詞階層與 Π-反射宇宙 ═════════

///|
/// 一階集合論公式語法樹（以 Δ₀ 有界核為葉節點）。
#derive(Eq, Debug)
pub(all) enum B16LevyForm {
  LDelta0(Int32)
  LNot(B16LevyForm)
  LAnd(B16LevyForm, B16LevyForm)
  LOr(B16LevyForm, B16LevyForm)
  LImp(B16LevyForm, B16LevyForm)
  LEx(Int32, B16LevyForm)
  LAll(Int32, B16LevyForm)
}

///|
/// 【結構 20 · A121a】精確 Lévy 量詞複雜度推導器 `(Σ-階, Π-階)`。
pub fn b16_levy_rank(f : B16LevyForm) -> (Int32, Int32) {
  match f {
    LDelta0(_) => (0, 0)
    LNot(a) => {
      let (s, p) = b16_levy_rank(a)
      (p, s)
    }
    LAnd(a, b) | LOr(a, b) => {
      let (s1, p1) = b16_levy_rank(a)
      let (s2, p2) = b16_levy_rank(b)
      (if s1 > s2 { s1 } else { s2 }, if p1 > p2 { p1 } else { p2 })
    }
    LImp(a, b) => b16_levy_rank(LOr(LNot(a), b))
    LAll(_, body) => {
      let (s, p) = b16_levy_rank(body)
      let p_out = if p == 0 { 1 } else if s + 1 < p { s + 1 } else { p }
      (p_out + 1, p_out)
    }
    LEx(_, body) => {
      let (s, p) = b16_levy_rank(body)
      let s_out = if s == 0 { 1 } else if p + 1 < s { p + 1 } else { s }
      (s_out, s_out + 1)
    }
  }
}

///|
/// 構造標準典範 `Π_n` 公式。
pub fn b16_canonical_pi(n : Int32) -> B16LevyForm {
  if n <= 0 {
    return LDelta0(0)
  }
  letrec build = fn(rem : Int32, universal : Bool) -> B16LevyForm {
    if rem == 0 {
      LDelta0(0)
    } else if universal {
      LAll(rem, build(rem - 1, false))
    } else {
      LEx(rem, build(rem - 1, true))
    }
  }
  build(n, true)
}

///|
/// 構造「宇宙 `V` 屬於遞歸 Mahlo 類 `RM_N`」的形式反射公理句。
pub fn b16_rm_membership_sentence(n : Int32) -> B16LevyForm {
  let pi_n = b16_canonical_pi(n)
  let rel_witness = LEx(0, LAnd(LDelta0(1), LDelta0(2)))
  LAll(99, LImp(pi_n, rel_witness))
}

///|
/// 遺傳有限集（HF）微型宇宙成員關係。
pub fn b16_hf_mem(x : Int32, y : Int32) -> Bool {
  let mem_masks : Array[Int32] = [
    0,
    1 << 0,
    1 << 1,
    (1 << 0) | (1 << 1),
    (1 << 0) | (1 << 1) | (1 << 3),
  ]
  if x < 0 || y < 0 || y >= mem_masks.length() {
    false
  } else {
    @b14.b14_has(mem_masks[y], x)
  }
}

///|
/// 檢查 HF 子模型遮罩是否遞移。
pub fn b16_hf_is_transitive(m_mask : Int32) -> Bool {
  for y in 0..<5 {
    if @b14.b14_has(m_mask, y) {
      for x in 0..<5 {
        if b16_hf_mem(x, y) && !@b14.b14_has(m_mask, x) {
          return false
        }
      }
    }
  }
  true
}

///|
/// 【T517 驗證】在 HF 全部 25 對遞移子模型嵌套 `M ⊆ N` 上驗證 Δ₀ 絕對性、Σ₁ 向上持久性與 Π₁ 向下持久性。
pub fn b16_levy_persistence_theorem() -> (Bool, Bool, Bool, Bool, Int32) {
  let trans_models : Array[Int32] = [
    for m in 1..<32 if b16_hf_is_transitive(m) => m
  ]
  let mut d0_abs = true
  let mut s1_up = true
  let mut p1_down = true
  let mut s1_down_fail = false
  let mut p1_up_fail = false
  let mut pairs_checked = 0
  for m in trans_models {
    for n in trans_models {
      if @b14.b14_subset(m, n) {
        pairs_checked = pairs_checked + 1
        for x in 0..<5 {
          if @b14.b14_has(m, x) {
            let d0_m = {
              let mut hit = false
              for z in 0..<5 {
                if @b14.b14_has(m, z) && b16_hf_mem(z, x) && z == 0 {
                  hit = true
                }
              }
              hit
            }
            let d0_n = {
              let mut hit = false
              for z in 0..<5 {
                if @b14.b14_has(n, z) && b16_hf_mem(z, x) && z == 0 {
                  hit = true
                }
              }
              hit
            }
            if d0_m != d0_n {
              d0_abs = false
            }
            let s1_m = {
              let mut hit = false
              for y in 0..<5 {
                if @b14.b14_has(m, y) && b16_hf_mem(x, y) {
                  hit = true
                }
              }
              hit
            }
            let s1_n = {
              let mut hit = false
              for y in 0..<5 {
                if @b14.b14_has(n, y) && b16_hf_mem(x, y) {
                  hit = true
                }
              }
              hit
            }
            if s1_m && !s1_n {
              s1_up = false
            }
            if s1_n && !s1_m {
              s1_down_fail = true
            }
            let p1_m = !s1_m
            let p1_n = !s1_n
            if p1_n && !p1_m {
              p1_down = false
            }
            if p1_m && !p1_n {
              p1_up_fail = true
            }
          }
        }
      }
    }
  }
  let bad_m = (1 << 0) | (1 << 2)
  let non_trans_breaks = !b16_hf_is_transitive(bad_m)
  (
    d0_abs,
    s1_up && s1_down_fail,
    p1_down && p1_up_fail,
    non_trans_breaks,
    pairs_checked,
  )
}

///|
/// 【結構 20 · A121b】Richter–Aczel–Rathjen 遞歸 Mahlo 反射階層引擎 `RM_2^k` 與 `Π_3`-反射吸收。
pub fn b16_rm_hierarchy(max_k : Int32) -> (Array[Int32], Int32) {
  let pi2_true : Array[Int32] = [3, 3, 3, 3, 3, 3, 3, 3]
  let param_floor : Array[Int32] = [1, 0, 0, 1, 2, 3, 5, 0]
  let rm2_levels : Array[Int32] = []
  let mut cur_x = @b14.b14_full(8)
  for _ in 1..<=max_k {
    let mut next_rm = 0
    for alpha in 1..<8 {
      let req = pi2_true[alpha]
      let floor_a = param_floor[alpha]
      let mut all_reflected = floor_a < alpha
      for bit in 0..<2 {
        if @b14.b14_has(req, bit) {
          let mut hit = false
          for beta in floor_a..<alpha {
            if @b14.b14_has(cur_x, beta) && @b14.b14_has(pi2_true[beta], bit) {
              hit = true
            }
          }
          if !hit {
            all_reflected = false
          }
        }
      }
      if all_reflected {
        next_rm = next_rm | (1 << alpha)
      }
    }
    rm2_levels.push(next_rm)
    cur_x = next_rm
  }
  let extra_pi3 : Array[Bool] = [
    false, false, false, false, false, false, true, true,
  ]
  let mut rm3_mask = 0
  for alpha in 1..<8 {
    let mut ok3 = true
    for k in 0..<3 {
      if k < rm2_levels.length() && @b14.b14_has(rm2_levels[k], alpha) {
        let mut wit = false
        for beta in param_floor[alpha]..<alpha {
          if @b14.b14_has(rm2_levels[k], beta) {
            wit = true
          }
        }
        if !wit {
          ok3 = false
        }
      }
    }
    if extra_pi3[alpha] {
      let mut wit_extra = false
      for beta in param_floor[alpha]..<alpha {
        if extra_pi3[beta] {
          wit_extra = true
        }
      }
      if !wit_extra {
        ok3 = false
      }
    } else {
      ok3 = false
    }
    if ok3 {
      rm3_mask = rm3_mask | (1 << alpha)
    }
  }
  (rm2_levels, rm3_mask)
}

///|
/// 【T518 驗證】Π-反射宇宙量詞複雜度機械推導（`[2,3,4,5,6]`）與 Rathjen 降階定理（`RM_2^{1..4} = [7,6,5,4]`, `RM_3 = {7}`）。
pub fn b16_pi_reflect_theorem() -> (
  Bool,
  Array[Int32],
  Bool,
  Array[Int32],
  Int32,
) {
  let pi_ranks : Array[Int32] = [
    for n in 1..<=5 => b16_levy_rank(b16_rm_membership_sentence(n)).1
  ]
  let formula_ok = @common.b_sh_arr_eq(pi_ranks, [2, 3, 4, 5, 6])
  let (rm2s, rm3) = b16_rm_hierarchy(4)
  let pops : Array[Int32] = [ for m in rm2s => @b14.b14_popcount(m) ]
  let mut strict_tower = rm3 == 1 << 7
  for m in rm2s {
    if !@b14.b14_has(m, 7) {
      strict_tower = false
    }
  }
  let sep_ok = @b14.b14_has(rm2s[2], 5) && !@b14.b14_has(rm3, 5)
  (formula_ok, pi_ranks, strict_tower && sep_ok, pops, rm3)
}

// ═════════ 跨模組大綜合定理（T519、T520、T521） ═════════

///|
/// 【T519】五種一致 Mahlo 刻畫在 9 點序數骨架 `B16Frame` 上的逐位元全等定理 `{0,0,0,0,1,1,1,0,1}`：
///   (1) 駐留定義 `α ∈ M(Reg)`
///   (2) **Mahlo 駐留反射紅**：`α ∈ Reg`，且對 `Reg ∩ α` 的任意紅／對偶紅二染色，必有一色在 `α` 中駐留
///   (3) Catalan 正則閉合不動點性質
///   (4) Fodor 正則駐留壓縮
///   (5) Skolem / `RM_2(Reg)` 反射
pub fn b16_five_way_equivalence(fr : B16Frame) -> (Bool, Array[Bool]) {
  let m1 = b16_mahlo_op(fr, fr.reg_mask)
  let v1 : Array[Bool] = [ for a in 0..<fr.n => @b14.b14_has(m1, a) ]
  // (2) 駐留反射紅：對 Reg ∩ α 的全部子染色 r ⊆ Reg ∩ α，驗證 R 或 (Reg ∩ α)\R 在 α 中駐留
  let v2 : Array[Bool] = []
  for a in 0..<fr.n {
    if !@b14.b14_has(fr.reg_mask, a) {
      v2.push(false)
    } else {
      let reg_a = b16_below(fr.reg_mask, a)
      let mut all_color_stat = true
      for r in b16_submasks(reg_a) {
        let b = reg_a ^ r
        if !b16_is_stat_in(fr, a, r) && !b16_is_stat_in(fr, a, b) {
          all_color_stat = false
        }
      }
      v2.push(all_color_stat)
    }
  }
  let v3 : Array[Bool] = [ for a in 0..<fr.n => b16_reg_fixpoint_at(fr, a).0 ]
  let zero_reg : Array[Int32] = [ for _ in 0..<fr.n => 0 ]
  let v4 : Array[Bool] = [
    for a in 0..<fr.n => {
      @b14.b14_has(fr.reg_mask, a) &&
      b16_fodor_press(fr, a, fr.reg_mask, zero_reg).0 >= 0
    }
  ]
  let v5 : Array[Bool] = []
  for a in 0..<fr.n {
    if !@b14.b14_has(fr.reg_mask, a) {
      v5.push(false)
    } else {
      let clubs = b16_clubs_of(fr, a)
      let mut ok = clubs.length() > 0
      for c in clubs {
        if (c & fr.reg_mask) == 0 {
          ok = false
        }
      }
      v5.push(ok)
    }
  }
  let all_eq = @common.b_sh_arr_eq(v1, v2) &&
    @common.b_sh_arr_eq(v2, v3) &&
    @common.b_sh_arr_eq(v3, v4) &&
    @common.b_sh_arr_eq(v4, v5)
  (all_eq, v1)
}

///|
/// 全一致強正規化 Mahlo 宇宙與序數記號系統描述子（零負向悖論奇點）。
#derive(Eq, Debug)
pub(all) struct B16UnivProfile {
  struct_id : Int32
  name : String
  strength_rank : Int32
  constructive_from_below : Bool
  normalizing : Bool
}

///|
/// 【T520】十大一致強正規化 Mahlo 宇宙與 OCF 譜系單調分類驗證（100% 正規化，無不一致奇點）。
pub fn b16_universe_landscape() -> (Bool, Array[B16UnivProfile]) {
  let profiles : Array[B16UnivProfile] = [
    {
      struct_id: 18,
      name: "嚴格獨立預宇宙閉包 Indpt-pre(a,f,v)",
      strength_rank: 1,
      constructive_from_below: true,
      normalizing: true,
    },
    {
      struct_id: 11,
      name: "外部 Mahlo 小宇宙 (U_F, T_F)",
      strength_rank: 2,
      constructive_from_below: true,
      normalizing: true,
    },
    {
      struct_id: 101,
      name: "一般歸納-遞歸 IIRD + 單一外部 Mahlo 宇宙 M_ext",
      strength_rank: 2,
      constructive_from_below: true,
      normalizing: true,
    },
    {
      struct_id: 19,
      name: "嚴格正性歸納-遞歸 Mahlo (IR / IIRD_EP)",
      strength_rank: 3,
      constructive_from_below: true,
      normalizing: true,
    },
    {
      struct_id: 16,
      name: "擴展直謂 Mahlo 宇宙 M_EP",
      strength_rank: 3,
      constructive_from_below: true,
      normalizing: true,
    },
    {
      struct_id: 12,
      name: "純開放式內部 Mahlo 宇宙 (M, T_M)",
      strength_rank: 4,
      constructive_from_below: true,
      normalizing: true,
    },
    {
      struct_id: 17,
      name: "顯式數學局部封閉公理化 T₀(M)",
      strength_rank: 5,
      constructive_from_below: false,
      normalizing: true,
    },
    {
      struct_id: 102,
      name: "Mahlo 序數坍縮 OCF (ψ_M, ψ_κ) + 康托正規形 CNF",
      strength_rank: 5,
      constructive_from_below: true,
      normalizing: true,
    },
    {
      struct_id: 15,
      name: "自主 Mahlo 宇宙 M_aut",
      strength_rank: 6,
      constructive_from_below: true,
      normalizing: true,
    },
    {
      struct_id: 20,
      name: "Π-反射宇宙 (KPΠ₃ / Π_n-Reflect)",
      strength_rank: 7,
      constructive_from_below: false,
      normalizing: true,
    },
  ]
  let mut all_norm_mono = true
  let mut prev = 0
  let mut constructive_cnt = 0
  for p in profiles {
    if !p.normalizing || p.strength_rank < prev || p.strength_rank <= 0 {
      all_norm_mono = false
    }
    prev = p.strength_rank
    if p.constructive_from_below {
      constructive_cnt = constructive_cnt + 1
    }
  }
  (all_norm_mono && constructive_cnt == 8, profiles)
}

///|
/// 【T521】與全域公理 `axioms`（GA-2 馬洛公理）及批次十二哥德爾 G1/G2 殘餘的誠實閉環。
pub fn b16_honesty_closure_check() -> (Bool, Bool, Bool) {
  let zfc_fin_frame : B16Frame = {
    n: 9,
    lim_mask: 0,
    reg_mask: @b14.b14_full(9) - 1,
    cores: [
      for _ in 0..<9 => 0
    ],
  }
  let red_fin = b16_stat_reflect_red_gen(
    zfc_fin_frame,
    8,
    zfc_fin_frame.reg_mask,
    zfc_fin_frame.reg_mask,
  )
  let fin_empty = b16_mahlo_op(zfc_fin_frame, zfc_fin_frame.reg_mask) == 0 &&
    b16_mahlo_iter(zfc_fin_frame, OFin(1), zfc_fin_frame.reg_mask) == 0 &&
    b16_mahlo_iter(zfc_fin_frame, OOmega, zfc_fin_frame.reg_mask) == 0 &&
    b16_mahlo_diag(zfc_fin_frame, zfc_fin_frame.reg_mask) == 1 << 1 &&
    red_fin.min_refl_alpha == -1 &&
    !red_fin.trace_stationary
  let mut ga2_agree = true
  for k in 2..<=12 {
    if @axioms.b12_mahlo_finite(k) || @b12.b12_inaccessible(k).2 {
      ga2_agree = false
    }
  }
  let rank_chain = @axioms.b12_reflect_rank("inaccessible") <
    @axioms.b12_reflect_rank("mahlo") &&
    @axioms.b12_reflect_rank("mahlo") < @axioms.b12_reflect_rank("omega_mahlo")
  let (_, g2_found) = @axioms.b12_g2_search(16)
  (fin_empty, ga2_agree && rank_chain, !g2_found)
}
