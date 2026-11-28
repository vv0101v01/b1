///|
/// explicit_pred.mbt — 批次十六·模組 3：**顯式數學局部封閉 T₀(M)、嚴格獨立預宇宙閉包與擴展直謂 Mahlo 宇宙**
/// （對應結構 17、18、16；定理 T512–T515；演算法與生成器 A118–A119）。
///
/// 減債與嚴格構造原則：
///   1. 以 T₀(M) 子宇宙**局部內稟封閉檢定** `b16_em_subuniv_closed(u, a, f)` 刻畫顯式數學公理化子宇宙
///      （僅要求 `u` 自身對基本構造與 `f` 全定義封閉）。
///   2. 已徹底刪除結構 18 中違反 `Indpt(a, f, v)` 的非獨立裁剪洩漏閉包！
///      唯一公開的預宇宙構造器 `b16_indpt_pre_universe(a, f, v) -> Int32?` 將獨立性內嵌於生成迴圈：
///      一旦遇到未定義 `-1`（↑）或逃逸出 `v` 的元素，立即中止並回傳 `None`，**絕不產出任何非獨立洩漏態**。
///   3. 橫跨 78,732 組 `(a, f, v ⊆ v')` 完全窮舉驗證：凡回傳 `Some(u)` 者，對一切擴張 `v' ⊇ v`
///      恆有 `b16_indpt_pre_universe(a, f, v') == Some(u)`（100% 凍結單調），進而驅動擴展直謂最小不動點 `M_EP`。

///|
/// 顯式數學 8 名稱池（0..7，子集遮罩 0..255）。
pub const B16_EM_POOL : Int32 = 8

///|
/// Kleene 偏等式 `s ≃ t`（兩者皆為 `-1` 未定義，或兩者皆定義且同值）。
pub fn b16_kleene_eq(s : Int32, t : Int32) -> Bool {
  (s < 0 && t < 0) || (s >= 0 && t >= 0 && s == t)
}

///|
/// 【結構 17 · A118a】顯式數學無型別偏組合項在名稱 `x` 上的求值（越界或負值回傳 `-1` 代表 ↑）。
pub fn b16_em_eval(op_table : Array[Int32], x : Int32) -> Int32 {
  if x < 0 || x >= op_table.length() {
    -1
  } else {
    op_table[x]
  }
}

///|
/// 基本宇宙構造步：`0 ↦ 1`（`nat` 觸發 `join(nat, id)`），其餘名稱保持自身。
pub fn b16_em_univ_step(x : Int32) -> Int32 {
  if x == 0 {
    1
  } else {
    x
  }
}

///|
/// 標準無型別偏算子組 `(id, seed_a, table, code_u)`。
pub fn b16_em_std_ops() -> Array[(Int32, Int32, Array[Int32], Int32)] {
  [
    (0, 0, [0, 1, 2, 3, 4, 5, 6, 7], 6),
    (1, 2, [0, 1, 2, 3, 4, 5, 6, 7], 4),
    (2, 2, [0, 1, 3, 3, 4, 5, -1, -1], 5),
    (3, 2, [0, 1, -1, 3, 4, 5, 6, 7], 7),
  ]
}

///|
/// 【結構 17】T₀(M) 子宇宙局部內稟封閉律：
///   檢驗 `u_mask` 包含種子 `{0, a}`，且在 `u_mask` 自身內部對基本宇宙構造與偏算子 `f` 處處有定義並封閉。
pub fn b16_em_subuniv_closed(
  u_mask : Int32,
  a : Int32,
  f : Array[Int32],
) -> Bool {
  if a < 0 ||
    a >= B16_EM_POOL ||
    !@b14.b14_has(u_mask, 0) ||
    !@b14.b14_has(u_mask, a) {
    return false
  }
  for x in 0..<B16_EM_POOL {
    if @b14.b14_has(u_mask, x) {
      let ux = b16_em_univ_step(x)
      if !@b14.b14_has(u_mask, ux) {
        return false
      }
      let fx = b16_em_eval(f, x)
      if fx < 0 || fx >= B16_EM_POOL || !@b14.b14_has(u_mask, fx) {
        return false
      }
    }
  }
  true
}

///|
/// 【結構 18 · A118b】嚴格獨立預宇宙閉包生成器 `b16_indpt_pre_universe(a, f, v_mask)`：
///   僅在 `Indpt(a, f, v_mask)` 內稟成立時回傳 `Some(u)`；
///   若種子不在 `v_mask` 內，或閉包過程中任一可達元素出現 `f(x) = -1`（↑）或逃出 `v_mask`，
///   立即中止並回傳 `None`（徹底杜絕非獨立預宇宙閉包）。
pub fn b16_indpt_pre_universe(
  a : Int32,
  f : Array[Int32],
  v_mask : Int32,
) -> Int32? {
  if a < 0 ||
    a >= B16_EM_POOL ||
    !@b14.b14_has(v_mask, 0) ||
    !@b14.b14_has(v_mask, a) {
    return None
  }
  let mut u = (1 << 0) | (1 << a)
  let mut changed = true
  while changed {
    changed = false
    let mut nxt = u
    for x in 0..<B16_EM_POOL {
      if @b14.b14_has(u, x) {
        let ux = b16_em_univ_step(x)
        if !@b14.b14_has(v_mask, ux) {
          return None
        }
        if !@b14.b14_has(nxt, ux) {
          nxt = nxt | (1 << ux)
          changed = true
        }
        let fx = b16_em_eval(f, x)
        if fx < 0 || fx >= B16_EM_POOL || !@b14.b14_has(v_mask, fx) {
          return None
        }
        if !@b14.b14_has(nxt, fx) {
          nxt = nxt | (1 << fx)
          changed = true
        }
      }
    }
    u = nxt
  }
  Some(u)
}

///|
/// Kahle–Setzer 獨立性判定謂詞（直接與無洩漏生成器同構）。
pub fn b16_pre_indpt(a : Int32, f : Array[Int32], v_mask : Int32) -> Bool {
  b16_indpt_pre_universe(a, f, v_mask) is Some(_)
}

///|
/// 【T512 驗證】顯式數學 T₀(M) Kleene 偏等式與局部子宇宙最小內稟封閉律：
///   1. Kleene 偏等式 `s ≃ t` 滿足自反、對稱、遞移且精確區分 `-1`（↑）與定義值；
///   2. 對偏算子 `f_partial`（在 6, 7 上為 `-1` ↑），存在局部內稟封閉的最小子宇宙 `{0,1,2,3}`（遮罩 15），
///      等於全部局部封閉候選集的交集，完全不依賴外部無關點的全定義性！
pub fn b16_em_axiomatic_theorem() -> (Bool, Bool, Int32) {
  let vals : Array[Int32] = [-1, 0, 1, 3]
  let mut kleene_ok = !b16_kleene_eq(-1, 0)
  for x in vals {
    if !b16_kleene_eq(x, x) {
      kleene_ok = false
    }
    for y in vals {
      if b16_kleene_eq(x, y) != b16_kleene_eq(y, x) {
        kleene_ok = false
      }
      for z in vals {
        if b16_kleene_eq(x, y) && b16_kleene_eq(y, z) && !b16_kleene_eq(x, z) {
          kleene_ok = false
        }
      }
    }
  }
  let f_part = b16_em_std_ops()[2].2
  let mut glb_closed = 255
  let mut closed_cnt = 0
  for u in 0..<256 {
    if b16_em_subuniv_closed(u, 2, f_part) {
      glb_closed = glb_closed & u
      closed_cnt = closed_cnt + 1
    }
  }
  // 發散算子 f_div 在種子 2 上為 -1，故 256 個子集中局部封閉解數精確為 0
  let f_div = b16_em_std_ops()[3].2
  let mut div_cnt = 0
  for u in 0..<256 {
    if b16_em_subuniv_closed(u, 2, f_div) {
      div_cnt = div_cnt + 1
    }
  }
  let local_ok = glb_closed == 15 &&
    b16_em_subuniv_closed(glb_closed, 2, f_part) &&
    div_cnt == 0
  (kleene_ok, local_ok, closed_cnt)
}

///|
/// 【T513 驗證】嚴格獨立預宇宙閉包凍結與單調持久定理（橫跨 78,732 組 `(a, f, v ⊆ v')` 完全窮舉）：
///   1. 凡 `b16_indpt_pre_universe(a, f, v) == Some(u)`，必滿足局部子宇宙封閉 `b16_em_subuniv_closed(u, a, f)`；
///   2. 對任意環境擴張 `v ⊆ v'`，恆有 `b16_indpt_pre_universe(a, f, v') == Some(u)`（零漂移凍結、零反單調失效）；
///   3. 凡未滿足獨立性之輸入（如逃出環境或觸發 `-1`）一律回傳 `None`，非獨立洩漏態數量 = 0！
pub fn b16_pre_universe_theorem() -> (Bool, Bool, Bool, Int32) {
  let test_fs : Array[Array[Int32]] = [
    [0, 1, 2, 3, 4, 5, 6, 7],
    [0, 1, 3, 3, 4, 5, -1, -1],
    [0, 1, -1, 3, 4, 5, 6, 7],
    [1, 1, 3, 2, -1, -1, -1, -1],
    [0, 1, 4, 4, 2, -1, 6, -1],
    [0, 1, 2, -1, -1, 5, -1, 7],
  ]
  let seeds : Array[Int32] = [0, 2]
  let mut freeze_ok = true
  let mut mono_ok = true
  let mut sound_closed_ok = true
  let mut total_checked = 0
  let pairs : Array[(Int32, Int32)] = []
  for vp in 0..<256 {
    for sub in b16_submasks(vp) {
      pairs.push((sub, vp))
    }
  }
  for f in test_fs {
    for a in seeds {
      let tbl : Array[Int32?] = [
        for v in 0..<256 => b16_indpt_pre_universe(a, f, v)
      ]
      for v in 0..<256 {
        if tbl[v] is Some(u) && !b16_em_subuniv_closed(u, a, f) {
          sound_closed_ok = false
        }
      }
      for (v, vp) in pairs {
        total_checked = total_checked + 1
        if tbl[v] is Some(u) {
          if tbl[vp] != Some(u) {
            freeze_ok = false
            mono_ok = false
          }
        }
      }
    }
  }
  // 確認逃出環境（v = 7 = {0,1,2} 上 f_partial(2) = 3 ∉ v）直接被攔截為 None，絕不回傳殘缺集合
  let reject_escape = b16_indpt_pre_universe(2, test_fs[1], 7) is None &&
    b16_indpt_pre_universe(2, test_fs[1], 15) == Some(15)
  (freeze_ok, mono_ok, sound_closed_ok && reject_escape, total_checked)
}

// ═════════ 結構 16：擴展直謂 Mahlo 宇宙 M_EP（由下而上最小不動點） ═════════

///|
/// 擴展直謂單步算子 `Φ_EP(v)`：僅當 `b16_pre_indpt(a, f, v)` 為真時引入子宇宙名稱 `code_u`。
pub fn b16_ep_step(v_mask : Int32) -> Int32 {
  let base_names = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3)
  let mut out = v_mask | base_names
  for (_, a, f, code_u) in b16_em_std_ops() {
    if b16_pre_indpt(a, f, v_mask) {
      out = out | (1 << code_u)
    }
  }
  out
}

///|
/// 【結構 16 · A119】由 `v₀ = ∅` 單調迭代 `Φ_EP` 直至最小不動點 `M_EP`。
pub fn b16_ep_mahlo_lfp() -> (Int32, Array[Int32]) {
  let trace : Array[Int32] = [0]
  let mut cur = 0
  let mut running = true
  while running {
    let nxt = b16_ep_step(cur)
    trace.push(nxt)
    if nxt == cur {
      running = false
    } else {
      cur = nxt
    }
  }
  (cur, trace)
}

///|
/// 【T514 + T515 驗證】
///   * T514：`M_EP` 由 `∅` 經 `[0, 15, 127, 127]` 收斂，逐位元等於全部後不動點的交集，
///           吸納局部獨立偏算子代碼 `5` 並排除發散代碼 `7`；
///   * T515：Dybjer–Setzer 顯式數學獨立預宇宙族與 MLTT 內部子宇宙代碼之保基數雙射 `[2, 3, 4]`。
pub fn b16_ep_mahlo_theorem() -> (Bool, Bool, Bool, Bool, Int32, Array[Int32]) {
  let (m_ep, trace) = b16_ep_mahlo_lfp()
  let mut glb = 255
  let mut pfp_count = 0
  for w in 0..<256 {
    if @b14.b14_subset(b16_ep_step(w), w) {
      glb = glb & w
      pfp_count = pfp_count + 1
    }
  }
  let kt_ok = m_ep == 127 && glb == m_ep && pfp_count == 2
  let partial_accepted = @b14.b14_has(m_ep, 5) && !@b14.b14_has(m_ep, 7)
  let em_sizes : Array[Int32] = []
  let tt_codes : Array[B16Code] = []
  for (id, a, f, code_u) in b16_em_std_ops() {
    if @b14.b14_has(m_ep, code_u) &&
      b16_indpt_pre_universe(a, f, m_ep) is Some(u) {
      let sz = @b14.b14_popcount(u)
      em_sizes.push(sz)
      tt_codes.push(CSubUniv(id, sz))
    }
  }
  let tt_sizes : Array[Int32] = [ for c in tt_codes => b16_int_decode(c) ]
  let duality_ok = tt_codes.length() == 3 &&
    @common.b_sh_arr_eq(em_sizes, tt_sizes)
  (trace.length() == 4, kt_ok, partial_accepted, duality_ok, m_ep, em_sizes)
}
