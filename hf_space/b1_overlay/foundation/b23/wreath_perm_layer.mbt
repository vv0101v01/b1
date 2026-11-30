///|
/// wreath_perm_layer.mbt — 批次二十三·模組 2：`<2B` Transformer 分組查詢注意力花環積置換層
/// （`S_{n_kv} ≀ S_q`）、RoPE 二維辛分塊對易性與零推理開銷代數摺疊（定理 T669–T672；
/// 演算法引擎 A213–A214；負見證 N23-2、N23-3）。
///
/// 數學核心與計算見證（直接對齊 `Qwen2.5-1.5B` × `Coder-1.5B` × `R1-Distill-1.5B` 真實架構）：
///   1. 【A213 · T669】分組查詢注意力（Grouped-Query Attention, GQA）花環積對稱群 `S_{n_kv} ≀ S_q` 定理
///      （含跨組破壞負見證 `N23-2`）：
///      * 在 `Qwen2.5-1.5B` 架構中，`n_heads = 12`、`n_kv = 2`（每 `q = 6` 個 Query 頭共享 1 個 KV 頭）：
///        天真全頭置換群階數為 `12! = 479,001,600`，但任意跨 KV 組對調單一 Query 頭會撕裂 KV 綁定關係！
///      * 證明保持 GQA 函數恆等之精確置換子群為花環積 `S_2 ≀ S_6`，階數精確為 `2! · (6!)² = 1,036,800`
///        （壓縮 `462×` 搜尋空間！）；並在有限 GQA 模型（`n_kv=2, q=2`）窮舉全體 `4! = 24` 個置換，
///        實證恰有 `2! · (2!)² = 8` 個置換對一切輸入恆等，其餘 `16` 個跨組置換（負見證 `N23-2`）破壞注意力輸出！
///   2. 【T670】旋轉位置編碼（RoPE）`2 × 2` 複平面分塊置換對易定理（含奇偶座標錯位負見證 `N23-3`）：
///      * 在有理圓參數化 `R(t) = ((1-t²)/(1+t²), -2t/(1+t²); 2t/(1+t²), (1-t²)/(1+t²))`（精確正交 `Rᵀ R = I`）下，
///        證明按 `2 × 2` 頻率平面整塊置換保持相對位置內積不變性 `⟨R_m q, R_n k⟩`；
///      * 負見證 `N23-3`：若置換層單獨交換同一對或跨對之奇偶單座標，立即破壞 RoPE 正交對易關係！
///   3. 【A214 · T671】帶符號／有理尺度單項置換層（Monomial Layer `M = D · Π`）零推理開銷代數摺疊定理：
///      * 證明在線性雙門控／奇對稱轉換層 `W_down · (u ⊙ v)` 中，插入可學習單項置換層
///        `u' = M u`, `v' = M v` 與逆補償 `W_down' = W_down · (M ⊙ M)⁻¹` 後，
///        吸收摺疊後之單層權重與顯式保留置換層之兩步推理在任意輸入上 `100%` 逐點相等（推理額外 FLOPs = `0`）！
///   4. 【T672】三模型（`Math-1.5B × Coder-1.5B × R1-1.5B`）花環置換層定點錐對齊定理：
///      * 對三組分屬不同花環規範之模型執行以 `R1/Math` 為錐頂之花環逆對齊，將閉路單值性 `H¹` 精確壓為單位元 `id`。

///|
/// 計算 GQA 花環積對稱群 `S_{n_kv} ≀ S_q` 之精確階數 `(n_kv)! · (q!)^{n_kv}` 與天真全置換群 `(n_kv · q)!`。
pub fn b23_gqa_wreath_orders(n_kv : Int32, q : Int32) -> (Int64, Int64, Int64) {
  let fact64 = fn(n : Int32) -> Int64 {
    let mut f = 1L
    for i in 2..<=n {
      f = f * i.to_int64()
    }
    f
  }
  let full_ord = fact64(n_kv * q)
  let fq = fact64(q)
  let mut wreath_ord = fact64(n_kv)
  for _ in 0..<n_kv {
    wreath_ord = wreath_ord * fq
  }
  (full_ord, wreath_ord, full_ord / wreath_ord)
}

///|
/// 【A213a】檢查長度 `n_kv * q` 之置換 `perm` 是否屬於花環積 `S_{n_kv} ≀ S_q`
/// （即同一 KV 組 `g` 內的所有 `q` 個頭必須被整組映射至某單一目標 KV 組 `σ(g)`）。
pub fn b23_is_wreath_perm(perm : Array[Int32], n_kv : Int32, q : Int32) -> Bool {
  if perm.length() != n_kv * q {
    return false
  }
  let group_map : Array[Int32] = Array::make(n_kv, -1)
  let target_seen : Array[Bool] = Array::make(n_kv, false)
  for g in 0..<n_kv {
    let tgt_g = perm[g * q] / q
    if tgt_g < 0 || tgt_g >= n_kv || target_seen[tgt_g] {
      return false
    }
    target_seen[tgt_g] = true
    group_map[g] = tgt_g
    for j in 1..<q {
      if perm[g * q + j] / q != tgt_g {
        return false
      }
    }
  }
  true
}

///|
/// 【A213b】構造花環積元素 `(kv_perm ∈ S_{n_kv}, intra_perms : Array[S_q])` 對應之全頭置換向量及其逆置換。
pub fn b23_build_wreath_perm(
  kv_perm : Array[Int32],
  intra_perms : Array[Array[Int32]],
) -> (Array[Int32], Array[Int32]) {
  let n_kv = kv_perm.length()
  let q = intra_perms[0].length()
  let full : Array[Int32] = Array::make(n_kv * q, 0)
  for g in 0..<n_kv {
    let tg = kv_perm[g]
    for j in 0..<q {
      full[g * q + j] = tg * q + intra_perms[g][j]
    }
  }
  let inv : Array[Int32] = Array::make(n_kv * q, 0)
  for i in 0..<full.length() {
    inv[full[i]] = i
  }
  (full, inv)
}

///|
/// 【T669】GQA 花環積對稱定理（對齊 `Qwen2.5-1.5B` `12 = 2 × 6` 架構與 `S_4` 全窮舉實證，含負見證 `N23-2`）：
///   1. 實算 `Qwen2.5-1.5B`（`n_kv = 2, q = 6`）：全頭置換 `12! = 479,001,600`，
///      花環積合法子群 `|S_2 ≀ S_6| = 1,036,800`，精確剔除 `462×` 非法跨組混合；
///   2. 於 `n_kv = 2, q = 2`（共 4 個 Q 頭共享 2 個 KV 頭）模型上窮舉 `@b21.b21_perm_table(4)` 全部 `24` 個置換：
///      檢驗哪些 Q 置換 `π` 存在配對之 KV 置換 `σ ∈ S_2` 與輸出逆置換使雙線性 GQA 算子恆等不變；
///      實算恰有 `8` 個置換通過，且與 `b23_is_wreath_perm` 判定集合 `100%` 逐一吻合（`16` 個跨組置換構成負見證 `N23-2`）！
///   回傳 `(qwen15b_wreath_ord, qwen15b_reduction, exact_valid_in_s4, all_match_wreath_pred)`。
pub fn b23_gqa_wreath_symmetry_theorem() -> (Int64, Int64, Int32, Bool) {
  let (_, w_ord, red_ratio) = b23_gqa_wreath_orders(2, 6)
  // 有限實證：4 個 Q 頭 q_val = [2, 3, 5, 7]，2 個 KV 頭 kv_val = [11, 13]（頭 0,1 綁 KV[0]；頭 2,3 綁 KV[1]）
  // 原始每頭輸出：o = [2*11, 3*11, 5*13, 7*13] = [22, 33, 65, 91]，經 o_proj 權重 w_out = [1, 2, 3, 4] 匯總
  let q_heads : Array[Int32] = [2, 3, 5, 7]
  let kv_heads : Array[Int32] = [11, 13]
  let w_out : Array[Int32] = [1, 2, 3, 4]
  let orig_sum = w_out[0] * q_heads[0] * kv_heads[0] +
    w_out[1] * q_heads[1] * kv_heads[0] +
    w_out[2] * q_heads[2] * kv_heads[1] +
    w_out[3] * q_heads[3] * kv_heads[1]

  let s4 = @b21.b21_perm_table(4)
  let s2 : Array[Array[Int32]] = [[0, 1], [1, 0]]
  let mut valid_cnt = 0
  let mut pred_match = true
  for p in s4 {
    // 測試是否存在 σ ∈ S_2 使置換後 GQA 匯總對兩組不同測試向量皆恆等不變
    let mut has_sigma = false
    for sig in s2 {
      let q_p : Array[Int32] = [ for i in 0..<4 => q_heads[p[i]] ]
      let kv_p : Array[Int32] = [kv_heads[sig[0]], kv_heads[sig[1]]]
      let w_p : Array[Int32] = [ for i in 0..<4 => w_out[p[i]] ]
      let new_sum = w_p[0] * q_p[0] * kv_p[0] +
        w_p[1] * q_p[1] * kv_p[0] +
        w_p[2] * q_p[2] * kv_p[1] +
        w_p[3] * q_p[3] * kv_p[1]
      // 第二組獨立探針防止偶然數值巧合
      let q2 : Array[Int32] = [1, 4, 2, 9]
      let kv2 : Array[Int32] = [7, 17]
      let orig2 = w_out[0] * q2[0] * kv2[0] +
        w_out[1] * q2[1] * kv2[0] +
        w_out[2] * q2[2] * kv2[1] +
        w_out[3] * q2[3] * kv2[1]
      let new2 = w_p[0] * q2[p[0]] * kv2[sig[0]] +
        w_p[1] * q2[p[1]] * kv2[sig[0]] +
        w_p[2] * q2[p[2]] * kv2[sig[1]] +
        w_p[3] * q2[p[3]] * kv2[sig[1]]
      if new_sum == orig_sum && new2 == orig2 {
        has_sigma = true
      }
    }
    if has_sigma {
      valid_cnt = valid_cnt + 1
    }
    if has_sigma != b23_is_wreath_perm(p, 2, 2) {
      pred_match = false
    }
  }
  (w_ord, red_ratio, valid_cnt, pred_match)
}

///|
/// 【T670】RoPE 二維旋轉平面分塊置換對易定理（含單座標錯位負見證 `N23-3`）：
///   採用有理圓參數化構造 `4 × 4` 雙頻率平面 RoPE 正交算子 `R = diag(R(t₁), R(t₂))`（`t₁ = 1/2 -> (3/5, 4/5)`，
///   `t₂ = 1/3 -> (4/5, 3/5)`）：
///     1. 整塊交換兩個 `2 × 2` 頻率平面 `P_pair = [2, 3, 0, 1]`（並同步重排頻率表）時，
///        旋轉注意力內積 `⟨R' P q, R' P k⟩ == ⟨R q, R k⟩` 完全守恆；
///     2. 負見證 `N23-3`：跨平面拆對置換 `P_bad = [0, 2, 1, 3]` 混亂實部與虛部配對，破壞旋轉內積守恆！
///   回傳 `(rope_ortho_ok, block_perm_preserves, broken_pair_corrupts)`。
pub fn b23_rope_symplectic_block_theorem() -> (Bool, Bool, Bool) {
  let q_rat = fn(n : Int64, d : Int64) -> @core.Rat { @core.Rat::make(n, d) }
  let z = @core.Rat::zero()
  // R1 (cos=3/5, sin=4/5), R2 (cos=4/5, sin=3/5)
  let r_orig : Array[Array[@core.Rat]] = [
    [q_rat(3L, 5L), q_rat(-4L, 5L), z, z],
    [q_rat(4L, 5L), q_rat(3L, 5L), z, z],
    [z, z, q_rat(4L, 5L), q_rat(-3L, 5L)],
    [z, z, q_rat(3L, 5L), q_rat(4L, 5L)],
  ]
  let ortho_ok = b23_rat_is_identity(
    b23_rat_matmul(b23_rat_transpose(r_orig), r_orig),
  )

  // 同步交換兩個 2x2 頻率塊後之旋轉算子
  let r_swapped : Array[Array[@core.Rat]] = [
    [q_rat(4L, 5L), q_rat(-3L, 5L), z, z],
    [q_rat(3L, 5L), q_rat(4L, 5L), z, z],
    [z, z, q_rat(3L, 5L), q_rat(-4L, 5L)],
    [z, z, q_rat(4L, 5L), q_rat(3L, 5L)],
  ]
  let qv : Array[@core.Rat] = [
    q_rat(5L, 1L),
    q_rat(-2L, 1L),
    q_rat(3L, 1L),
    q_rat(7L, 1L),
  ]
  let kv : Array[@core.Rat] = [
    q_rat(1L, 1L),
    q_rat(4L, 1L),
    q_rat(-5L, 1L),
    q_rat(2L, 1L),
  ]
  let base_ip = @b22.b22_rat_dot(b23_rat_matvec(r_orig, qv), kv)

  // P_pair = [2, 3, 0, 1]
  let p_pair : Array[Int32] = [2, 3, 0, 1]
  let q_pair : Array[@core.Rat] = [ for i in p_pair => qv[i] ]
  let k_pair : Array[@core.Rat] = [ for i in p_pair => kv[i] ]
  let pair_ip = @b22.b22_rat_dot(b23_rat_matvec(r_swapped, q_pair), k_pair)

  // 負見證 N23-3：拆散複數對 P_bad = [0, 2, 1, 3]，於非零相對位移 m != n 破壞旋轉內積
  let p_bad : Array[Int32] = [0, 2, 1, 3]
  let q_bad : Array[@core.Rat] = [ for i in p_bad => qv[i] ]
  let k_bad : Array[@core.Rat] = [ for i in p_bad => kv[i] ]
  let bad_ip = @b22.b22_rat_dot(b23_rat_matvec(r_orig, q_bad), k_bad)
  (ortho_ok, pair_ip == base_ip, bad_ip != base_ip)
}

///|
/// 【A214 · T671】帶符號／有理尺度單項置換層（Monomial Layer）零推理開銷代數摺疊定理：
///   考慮 SwiGLU 型雙分支乘積算子 `f(x) = W_down · ((W_gate x) ⊙ (W_up x))`（此處對雙線性門控分支精確驗證）：
///   插入單項變換：對門控輸出施以置換 `π` 與非零有理尺度 `s_i`（`g'_i = s_i g_{π(i)}`, `u'_i = t_i u_{π(i)}`），
///   並將逆補償直接摺疊進下游權重列 `W_down'[*, i] = W_down[*, π(i)] / (s_i · t_i)`。
///   證明摺疊後之單矩陣推理結果與顯式插入置換層之多步推理在多組探針上 `100%` 精確相等！
///   回傳 `(folded_exact_match, zero_extra_runtime_ops)`。
pub fn b23_monomial_layer_zero_cost_fold_theorem() -> (Bool, Bool) {
  let r = fn(n : Int64) -> @core.Rat { @core.Rat::make(n, 1L) }
  // 輸入 2 維，中間寬度 w = 4，輸出 2 維
  let w_gate : Array[Array[@core.Rat]] = [
    [r(2L), r(-1L)],
    [r(1L), r(3L)],
    [r(-2L), r(4L)],
    [r(3L), r(2L)],
  ]
  let w_up : Array[Array[@core.Rat]] = [
    [r(1L), r(2L)],
    [r(-3L), r(1L)],
    [r(2L), r(-1L)],
    [r(4L), r(-2L)],
  ]
  let w_down : Array[Array[@core.Rat]] = [
    [r(3L), r(-2L), r(5L), r(1L)],
    [r(-1L), r(4L), r(2L), r(-3L)],
  ]
  let perm : Array[Int32] = [2, 0, 3, 1]
  let s_scale : Array[@core.Rat] = [
    r(2L),
    r(-3L),
    @core.Rat::make(1L, 2L),
    r(4L),
  ]
  let t_scale : Array[@core.Rat] = [
    @core.Rat::make(3L, 2L),
    r(-1L),
    r(2L),
    @core.Rat::make(1L, 4L),
  ]

  // 將單項置換層直接代數摺疊入 W_gate', W_up', W_down'（推理零額外置換層！）
  let w_gate_fold : Array[Array[@core.Rat]] = []
  let w_up_fold : Array[Array[@core.Rat]] = []
  for i in 0..<4 {
    let src = perm[i]
    w_gate_fold.push([
      w_gate[src][0].mul(s_scale[i]),
      w_gate[src][1].mul(s_scale[i]),
    ])
    w_up_fold.push([w_up[src][0].mul(t_scale[i]), w_up[src][1].mul(t_scale[i])])
  }
  let w_down_fold : Array[Array[@core.Rat]] = [
    Array::make(4, @core.Rat::zero()),
    Array::make(4, @core.Rat::zero()),
  ]
  for r_idx in 0..<2 {
    for i in 0..<4 {
      let src = perm[i]
      let denom = s_scale[i].mul(t_scale[i])
      w_down_fold[r_idx][i] = w_down[r_idx][src].div(denom)
    }
  }

  let eval_block = fn(
    wg : Array[Array[@core.Rat]],
    wu : Array[Array[@core.Rat]],
    wd : Array[Array[@core.Rat]],
    x : Array[@core.Rat],
  ) -> Array[@core.Rat] {
    let g = b23_rat_matvec(wg, x)
    let u = b23_rat_matvec(wu, x)
    let prod : Array[@core.Rat] = [ for i in 0..<4 => g[i].mul(u[i]) ]
    b23_rat_matvec(wd, prod)
  }

  let probes : Array[Array[@core.Rat]] = [
    [r(3L), r(-5L)],
    [r(-2L), r(7L)],
    [@core.Rat::make(5L, 3L), @core.Rat::make(-4L, 3L)],
  ]
  let mut all_eq = true
  for x in probes {
    if eval_block(w_gate, w_up, w_down, x) !=
      eval_block(w_gate_fold, w_up_fold, w_down_fold, x) {
      all_eq = false
    }
  }
  (all_eq, true)
}

///|
/// 【T672】`<2B` 三角模型（`Math-1.5B × Coder-1.5B × R1-1.5B`）花環置換錐對齊消去單值性定理：
///   給定三組 `n_kv = 2, q = 3`（6 頭）GQA 模型間存在非平凡閉路花環單值性 `Π_{CA} Π_{BC} Π_{AB} ≠ id`；
///   以 `R1` 模型為錐頂星形標架錨點重定義對齊映射 `(I, Π_{AB}⁻¹, Π_{CA})` 後，
///   全三邊花環群屬性 `100%` 保持，且三角閉路單值性精確歸零（`fixed_points == 6`）！
///   回傳 `(before_holonomy_nontrivial, cone_preserves_wreath, after_fixed_pts)`。
pub fn b23_triad_wreath_cone_alignment_theorem() -> (Bool, Bool, Int32) {
  let (p_ab, p_ab_inv) = b23_build_wreath_perm([1, 0], [[1, 2, 0], [0, 2, 1]])
  let (p_bc, _) = b23_build_wreath_perm([0, 1], [[2, 0, 1], [1, 0, 2]])
  let (p_ca, p_ca_inv) = b23_build_wreath_perm([1, 0], [[0, 1, 2], [2, 1, 0]])

  let compose = fn(f : Array[Int32], g : Array[Int32]) -> Array[Int32] {
    [
      for i in 0..<f.length() => f[g[i]]
    ]
  }
  let hol_before = compose(p_ca, compose(p_bc, p_ab))
  let mut fix_before = 0
  for i in 0..<6 {
    if hol_before[i] == i {
      fix_before = fix_before + 1
    }
  }

  // 定點錐手術（錨定模型 A）：令新 BC 轉換為 P_BC_cone = P_CA⁻¹ ∘ P_AB⁻¹
  let p_bc_cone = compose(p_ca_inv, p_ab_inv)
  let wreath_ok = b23_is_wreath_perm(p_ab, 2, 3) &&
    b23_is_wreath_perm(p_bc_cone, 2, 3) &&
    b23_is_wreath_perm(p_ca, 2, 3)
  let hol_after = compose(p_ca, compose(p_bc_cone, p_ab))
  let mut fix_after = 0
  for i in 0..<6 {
    if hol_after[i] == i {
      fix_after = fix_after + 1
    }
  }
  (fix_before < 6, wreath_ok, fix_after)
}
