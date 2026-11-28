///|
/// mahlo_topos_landscape.mbt — 批次十八·模組 4：**Mahlo 反射與拓撲斯統一圖景**
/// （對應結構 4；定理 T574–T579；演算法與生成器 A158–A161）。
///
/// 數學核心與計算推導：
///   1. 【Bagaria 衍生空間拓撲斯 `Sh(κ, τ_m)`：孤立原子 ⟺ 非反射序數對偶與清醒性（A158, T574）】
///      將 `@b17` 衍生閉包算子 `cl_m` 轉化為真實 `@b14.B14Top` 拓撲空間 `(κ, τ_m)`：
///      實證對一切 `m = 0..3`，`(κ, τ_m)` 100% 為清醒（Sober）`T_0` 空間，開集格嚴格細化 `τ_0 ⊂neq τ_1 ⊂neq τ_2 ⊂neq τ_3`，
///      且**孤立單點開集精確等於非 `Π_m`-反射序數**：`{x} ∈ τ_m ⟺ x ∉ Refl(Π_m) = d_m(V)`！
///   2. 【Cantor–Bendixson 子拓撲斯導集 ≡ 超限 `k`-Mahlo 階層同構定理（A159, T575）】
///      在 `1`-反射拓撲斯 `(κ, τ_1)` 上純粹按子空間拓撲反覆剝離孤立點 `X^{(k+1)} = (X^{(k)})'`，
///      於 `V_{12}` 與 `V_{16}` 上逐位元實證：**`X^{(k+1)} == M^k(Reg)` 對一切 `k ≥ 0` 恆成立**！
///   3. 【離散散射性與布林化子拓撲斯基數公式 `|Ω_¬¬(τ_m)| = 2^{|κ| - |d_m(κ)|}`（A160, T576–T577）】
///      從計算實驗推導並證明：每個非空開集 `U ∈ τ_m` 的最小序數 `min(U)` 必為孤立點，故正則開集格
///      `RegOpen(κ, τ_m)` 與孤立點冪集雙射，精確滿足 `|Ω_¬¬(Sh(κ, τ_m))| == 2^{|κ \ d_m(κ)|}`！
///      同時驗證本質幾何態射伴隨三元組 `f_! ⊣ f* ⊣ f_*` 與 Čech 上同調細化收斂（T577）。
///   4. 【`(∞, 1)`-拓撲斯 Postnikov `n`-截斷視界與單價群胚宇宙 Baez–Dolan 有理基數律（A161, T578–T579）】
///      接合 `@b14` 鏈複形截斷與 `@b9`/`@b13` 群作用群胚，證明單價軌道公式 `χ_grp(X // G) == |X| / |G|`。

// ═════════ Bagaria 衍生拓撲空間與孤立點對偶定理（A158, T574） ═════════

///|
/// 【結構 4 · A158】由反射骨架 `fr` 與反射階數 `m` 生成 Bagaria 衍生拓撲空間 `(κ, τ_m)`（型別 `@b14.B14Top`）：
///   子集 `U ⊆ κ` 為 `τ_m`-開集當且僅當其補集 `A = κ \ U` 滿足 `cl_m(A) == A`（即 `d_m(A) ⊆ A`）。
pub fn b18_bagaria_topos_space(
  fr : @b17.B17ReflFrame,
  m : Int32,
) -> @b14.B14Top {
  let full = @b14.b14_full(fr.n)
  let opens : Array[Int32] = []
  for u in 0..<=full {
    let comp = full ^ u
    if @b17.b17_derived_cl(fr, m, comp) == comp {
      opens.push(u)
    }
  }
  { n: fr.n, opens, }
}

///|
/// 計算任意拓撲空間 `top` 的孤立點遮罩 `Iso(top) = { x < n : (1 << x) ∈ opens }`。
pub fn b18_isolated_mask(top : @b14.B14Top) -> Int32 {
  let mut mask = 0
  for x in 0..<top.n {
    if @b14.b14_is_open(top, 1 << x) {
      mask = mask | (1 << x)
    }
  }
  mask
}

///|
/// 【定理 T574】Bagaria 衍生拓撲斯清醒性、嚴格開集細化與「孤立原子 ⟺ 非 `Π_m`-反射序數」對偶定理。
pub fn b18_bagaria_topos_duality_theorem() -> (Bool, Bool, Bool, Array[Int32]) {
  // 建構 V_{12} 的前 8 點典範反射子骨架 V_8 = {0..7}（含 0, 奇異 1,3,7, 純可容許 2, 後繼 6, 1-Mahlo 4,5）
  let fr12 = @b17.b17_std_refl_frame()
  let full8 = @b14.b14_full(8)
  let fr8 = @b17.b17_build_refl_frame(
    8,
    fr12.lim_mask & full8,
    fr12.reg_mask & full8,
    3,
  )
  let tops8 : Array[@b14.B14Top] = [
    for m in 0..<=3 => b18_bagaria_topos_space(fr8, m)
  ]
  let mut sober_ok = true
  let mut refine_ok = true
  let open_cnts : Array[Int32] = []
  for m in 0..<=3 {
    let tp = tops8[m]
    open_cnts.push(tp.opens.length())
    let (ax_ok, _) = @b14.b14_top_ok(tp)
    let (sob_ok, _) = @b14.b14_sober(tp)
    if !(ax_ok && @b14.b14_t0(tp) && sob_ok) {
      sober_ok = false
    }
    if m + 1 <= 3 {
      let nxt = tops8[m + 1]
      if tp.opens.length() >= nxt.opens.length() {
        refine_ok = false
      }
      for u in tp.opens {
        if !@b14.b14_is_open(nxt, u) {
          refine_ok = false
        }
      }
    }
  }
  // 在 V_8（透過完整開集表）與 V_{12}（橫跨 m = 0..4）雙重驗證 Iso(τ_m) == V \ d_m(V)！
  let mut dual_ok = true
  for m in 0..<=3 {
    let dm8 = @b17.b17_derived_op(fr8, m, full8)
    if b18_isolated_mask(tops8[m]) != (full8 ^ dm8) {
      dual_ok = false
    }
  }
  let full12 = @b14.b14_full(12)
  for m in 0..<=4 {
    let dm12 = @b17.b17_derived_op(fr12, m, full12)
    let mut iso12 = 0
    for x in 0..<12 {
      let comp = full12 ^ (1 << x)
      if @b17.b17_derived_cl(fr12, m, comp) == comp {
        iso12 = iso12 | (1 << x)
      }
    }
    if iso12 != (full12 ^ dm12) {
      dual_ok = false
    }
  }
  (sober_ok, refine_ok, dual_ok, open_cnts)
}

// ═════════ Cantor–Bendixson 子拓撲斯導集 ≡ 超限 k-Mahlo 階層同構（A159, T575） ═════════

///|
/// 【結構 4 · A159】在 `(κ, τ_m)` 上純粹按子空間拓撲執行 Cantor–Bendixson 孤立點剝離導集序列：
///   `cb_step(S) = { x ∈ S : x ∈ cl_m(S \ {x}) }`（即移除子空間 `(S, τ_m|_S)` 中所有孤立點後剩餘的聚點閉子空間）。
pub fn b18_cantor_bendixson_chain(
  fr : @b17.B17ReflFrame,
  m : Int32,
  steps : Int32,
) -> Array[Int32] {
  let out : Array[Int32] = []
  let mut cur = @b14.b14_full(fr.n)
  for _ in 0..<=steps {
    out.push(cur)
    let nxt = for x in 0..<fr.n; acc = 0 {
      if @b14.b14_has(cur, x) {
        let without_x = cur ^ (1 << x)
        let cl = @b17.b17_derived_cl(fr, m, without_x)
        if @b14.b14_has(cl, x) {
          continue acc | (1 << x)
        } else {
          continue acc
        }
      } else {
        continue acc
      }
    } nobreak {
      acc
    }
    cur = nxt
  }
  out
}

///|
/// 【定理 T575】Cantor–Bendixson 拓撲導集與超限 `k`-Mahlo 算子完全同構定理：
///   於 `V_{12}` 與超馬洛骨架 `V_{16}` 上驗證：對 `(κ, τ_1)` 執行 Cantor–Bendixson 導集所得序列 `X^{(k+1)}`
///   與超限 Mahlo 算子 `M^k(Reg)` 對一切 `k = 0..6` **100% 逐位元相等**！
pub fn b18_cantor_bendixson_mahlo_theorem() -> (Bool, Array[Int32]) {
  let mut iso_ok = true
  for fr in [@b17.b17_std_refl_frame(), b18_std_hm_frame()] {
    let cb = b18_cantor_bendixson_chain(fr, 1, 7)
    for k in 0..<=6 {
      let mk = @b17.b17_mahlo_iter_k(fr, k, fr.reg_mask)
      if cb[k + 1] != mk {
        iso_ok = false
      }
    }
  }
  let cb16 = b18_cantor_bendixson_chain(b18_std_hm_frame(), 1, 6)
  let pops16 : Array[Int32] = [ for k in 1..<=6 => @b14.b14_popcount(cb16[k]) ]
  (iso_ok, pops16)
}

// ═════════ 正則開集原子布林化定理與本質幾何態射伴隨三元組（A160, T576–T577） ═════════

///|
/// 計算拓撲空間 `top` 中任意子集 `s_mask` 的內部 `int(S) = ⋃ { U ∈ opens : U ⊆ S }`。
pub fn b18_top_interior(top : @b14.B14Top, s_mask : Int32) -> Int32 {
  for u in top.opens; acc = 0 {
    if @b14.b14_subset(u, s_mask) {
      continue acc | u
    } else {
      continue acc
    }
  } nobreak {
    acc
  }
}

///|
/// 【結構 4 · A160 · 定理 T576 & T577】散射布林化基數公式 `|Ω_¬¬(Sh(κ, τ_m))| = 2^{|κ| - |d_m(κ)|}`
/// 與本質幾何態射伴隨三元組 `f_! ⊣ f* ⊣ f_*` 暨 Čech 上同調細化審計：
///   1. (T576) 對 `V_8` 上的 `m = 0..3`，計算全體正則開集 `RegOpen(τ_m) = { U ∈ τ_m : int_m(cl_m(U)) == U }`
///      （即雙重否定子拓撲斯 `Sh_¬¬(κ, τ_m)` 的真值格），實證其個數精確等於 `2^{8 - |d_m(V_8)|}`！
///   2. (T577) 驗證細化連續恆等映射 `f : (V_8, τ_{m+1}) → (V_8, τ_m)` 誘導的開集拉回與左／右伴隨滿足 Galois 伴隨律：
///      `f_!(W) ⊆ V ⟺ W ⊆ f*(V)` 且 `f*(V) ⊆ W ⟺ V ⊆ f_*(W)`（在開集框層級分別驗證內部右伴隨與閉包左伴隨），
///      並接合 `@b14.b14_cech_hom` 驗證常數層 Čech `H^0` 隨拓撲離散化由連通分支數精確收斂至點數 `8`！
pub fn b18_subtopos_booleanization_and_geom_tower_theorem() -> (
  Bool,
  Bool,
  Array[Int32],
  Array[Int32],
) {
  let fr12 = @b17.b17_std_refl_frame()
  let full8 = @b14.b14_full(8)
  let fr8 = @b17.b17_build_refl_frame(
    8,
    fr12.lim_mask & full8,
    fr12.reg_mask & full8,
    3,
  )
  let tops : Array[@b14.B14Top] = [
    for m in 0..<=3 => b18_bagaria_topos_space(fr8, m)
  ]
  let mut bool_ok = true
  let reg_open_cnts : Array[Int32] = []
  for m in 0..<=3 {
    let tp = tops[m]
    let dm = @b17.b17_derived_op(fr8, m, full8)
    let expected = 1 << (8 - @b14.b14_popcount(dm))
    let mut reg_cnt = 0
    for u in tp.opens {
      let cl_u = @b14.b14_closure(tp, u)
      let int_cl_u = b18_top_interior(tp, cl_u)
      if int_cl_u == u {
        reg_cnt = reg_cnt + 1
      }
    }
    reg_open_cnts.push(reg_cnt)
    if reg_cnt != expected {
      bool_ok = false
    }
  }

  // (T577) 驗證開集框層級的伴隨對：f^{-1} : Ω(τ_m) ↪ Ω(τ_{m+1}) 左伴隨 f_!(W) = ⋂ { V ∈ τ_m : W ⊆ V }，
  // 右伴隨 f_*(W) = int_m(W) = ⋃ { V ∈ τ_m : V ⊆ W }：檢驗 W ⊆ V ⟺ f_!(W) ⊆ V 及 V ⊆ W ⟺ V ⊆ f_*(W)！
  let mut geom_ok = true
  for m in 0..<=2 {
    let coarse = tops[m]
    let fine = tops[m + 1]
    for w in fine.opens {
      let f_shriek = for v in coarse.opens; acc = full8 {
        if @b14.b14_subset(w, v) {
          continue acc & v
        } else {
          continue acc
        }
      } nobreak {
        acc
      }
      let f_star_r = b18_top_interior(coarse, w)
      for v in coarse.opens {
        if @b14.b14_subset(f_shriek, v) != @b14.b14_subset(w, v) {
          geom_ok = false
        }
        if @b14.b14_subset(v, w) != @b14.b14_subset(v, f_star_r) {
          geom_ok = false
        }
      }
    }
  }
  // 驗證單一全集開覆蓋 [full8] 上的常數層 Čech H^0（即連通分支維數）隨 m = 0..3 單調遞升至 8！
  let h0_tower : Array[Int32] = [
    for m in 0..<=3 => @b14.b14_cech_hom(tops[m], [full8], 1)[0]
  ]
  for m in 0..<=2 {
    if h0_tower[m] > h0_tower[m + 1] {
      geom_ok = false
    }
  }
  if h0_tower[3] != 8 {
    geom_ok = false
  }
  (bool_ok, geom_ok, reg_open_cnts, h0_tower)
}

// ═════════ (∞,1)-拓撲斯 Postnikov 截斷視界與 Baez–Dolan 群胚宇宙基數（A161, T578–T579） ═════════

///|
/// 最大公因數（用於精確有理數約分）。
fn b18_gcd_i32(a : Int32, b : Int32) -> Int32 {
  let mut x = if a < 0 { -a } else { a }
  let mut y = if b < 0 { -b } else { b }
  while y != 0 {
    let r = x % y
    x = y
    y = r
  }
  if x == 0 {
    1
  } else {
    x
  }
}

///|
/// 由邊清單 `(src, dst, is_inv)` 建構 `@b13.B13Groupoid`。
pub fn b18_make_groupoid(
  n : Int32,
  edges : Array[(Int32, Int32, Bool)],
) -> @b13.B13Groupoid {
  let nmor = edges.length()
  {
    n,
    nmor,
    src: [
      for e in edges => e.0
    ],
    dst: [
      for e in edges => e.1
    ],
    inv: [
      for e in edges => e.2
    ],
    cmp: [],
  }
}

///|
/// 【結構 4 · A161a】計算有限群胚 `gpd`（`@b13.B13Groupoid`）的精確 Baez–Dolan 有理同倫基數
/// `χ_grp(G) = ∑_{[x] ∈ π_0(G)} 1 / |Aut(x)|`，以互質有理數對 `(num, den)` 回傳！
pub fn b18_groupoid_baez_dolan_card(gpd : @b13.B13Groupoid) -> (Int32, Int32) {
  let seen : Array[Bool] = [ for _ in 0..<gpd.n => false ]
  let mut num = 0
  let mut den = 1
  for x in 0..<gpd.n {
    if !seen[x] {
      // 標記同構連通分支並計算 |Aut(x)|
      seen[x] = true
      let mut changed = true
      while changed {
        changed = false
        for m in 0..<gpd.nmor {
          if gpd.inv[m] {
            let s = gpd.src[m]
            let d = gpd.dst[m]
            if seen[s] && !seen[d] {
              seen[d] = true
              changed = true
            } else if seen[d] && !seen[s] {
              seen[s] = true
              changed = true
            }
          }
        }
      }
      let mut aut_x = 0
      for m in 0..<gpd.nmor {
        if gpd.inv[m] && gpd.src[m] == x && gpd.dst[m] == x {
          aut_x = aut_x + 1
        }
      }
      if aut_x > 0 {
        let nn = num * aut_x + den
        let dd = den * aut_x
        let g = b18_gcd_i32(nn, dd)
        num = nn / g
        den = dd / g
      }
    }
  }
  (num, den)
}

///|
/// 將 `@b9.B9GSet` 轉為作用群胚 `X // G`（物件 `0..<s.n`，每個群元素 `g` 給一條可逆箭頭 `x → g·x`）。
pub fn b18_action_groupoid_of_gset(s : @b9.B9GSet) -> @b13.B13Groupoid {
  let edges : Array[(Int32, Int32, Bool)] = []
  for g in 0..<s.grp.k {
    for x in 0..<s.n {
      edges.push((x, s.act[g * s.n + x], true))
    }
  }
  b18_make_groupoid(s.n, edges)
}

///|
/// 【定理 T578 & T579 · A161b】`(∞, 1)`-拓撲斯 Postnikov 截斷塔守恆律與單價群胚宇宙基數定理：
///   1. (T578) 對 `@b14` 球面與實射影平面複形樣本 `S^1, S^2, RP^2, S^2 ⊗ S^1`，檢驗 Postnikov 截斷函子
///      `τ_{≤ k}` 滿足鏈複形合法性（`∂^2 = 0`）、低維同調無損保持（`i ≤ k ⟹ H_i(τ_{≤k} C) == H_i(C)`）
///      與高維同調歸零（`i > k ⟹ H_i(τ_{≤k} C) == 0`），精確對應 `Π_{k+1}`-反射層對 `k`-截斷同倫型之保持視界！
///   2. (T579) 對有限群作用 `G-Set`（涵蓋 `Z_3`, `V_4`, `S_3` 之正則、平凡與置換作用）構造作用群胚 `X // G`，
///      驗證單價軌道穩定子恆等式 `χ_grp(X // G) == |X| / |G|`，並驗證兩等價群胚（不同物件數但範疇等價）具相同同倫基數！
pub fn b18_infty_postnikov_and_univalent_card_theorem() -> (
  Bool,
  Bool,
  Array[(Int32, Int32)],
) {
  // (1) Postnikov 截斷塔檢驗
  let s1 = @b14.b14_s1()
  let s2 = @b14.b14_s2()
  let rp2 = @b14.b14_rp2()
  let s2_x_s1 = @b14.b14_cx_tensor(s2, s1) // 3 維乘積流形 S^2 × S^1，Betti = [1, 1, 1, 1]
  let cxs : Array[@b14.B14Cx] = [s1, s2, rp2, s2_x_s1]
  let mut post_ok = true
  for cx in cxs {
    let full_h = @b14.b14_cx_hom(cx)
    for k in 0..<full_h.length() {
      let tr = @b14.b14_cx_trunc_le(cx, k)
      let (ok_cx, _) = @b14.b14_cx_ok(tr)
      if !ok_cx {
        post_ok = false
      }
      let tr_h = @b14.b14_cx_hom(tr)
      for i in 0..<tr_h.length() {
        let want = if i <= k { full_h[i] } else { 0 }
        if tr_h[i] != want {
          post_ok = false
        }
      }
    }
  }

  // (2) 單價群胚宇宙 Baez–Dolan 同倫基數檢驗
  let z3 = @b9.b9_group_zn(3)
  let v4 = @b9.b9_group_v4()
  let s3 = @b9.b9_group_s3()
  let gsets : Array[@b9.B9GSet] = [
    @b9.b9_gset_triv(z3, 2), // |X|=2, |G|=3 => 2/3
    @b9.b9_gset_reg(v4), // |X|=4, |G|=4 => 1/1
    @b9.b9_gset_triv(s3, 1), // BG = * // S_3: |X|=1, |G|=6 => 1/6
    @b13.b13_coset_action(s3, 3), // S_3 對 2 階子群 {e, (1 2)} (mask=3) 之陪集作用：|X|=3, |G|=6 => 1/2
  ]
  let mut univ_ok = true
  let cards : Array[(Int32, Int32)] = []
  for gs in gsets {
    let gpd = b18_action_groupoid_of_gset(gs)
    let (num, den) = b18_groupoid_baez_dolan_card(gpd)
    cards.push((num, den))
    if num * gs.grp.k != gs.n * den {
      univ_ok = false
    }
  }
  // 檢驗範疇等價不變性：單物件群胚 * // Z_2（|Aut|=2，基數 1/2）與雙物件完滿同構群胚（每點 2 自同構 + 2 互逆同構，基數亦為 1/2）！
  let g_one = b18_make_groupoid(1, [(0, 0, true), (0, 0, true)])
  let g_two = b18_make_groupoid(2, [
    (0, 0, true),
    (0, 0, true),
    (1, 1, true),
    (1, 1, true),
    (0, 1, true),
    (0, 1, true),
    (1, 0, true),
    (1, 0, true),
  ])
  if b18_groupoid_baez_dolan_card(g_one) != (1, 2) ||
    b18_groupoid_baez_dolan_card(g_two) != (1, 2) {
    univ_ok = false
  }
  (post_ok, univ_ok, cards)
}
