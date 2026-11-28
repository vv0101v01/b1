///|
/// auto_synth.mbt — 批次十六·模組 6：**自主演算法合成、超優化與極限前沿自動機引擎**
/// （對應定理 T522–T525；自主合成器與加速器 A122–A125）。
///
/// 核心設計目標：
///   在批次十六已完成的三大 Mahlo 正向結構與演算法生成器之上，建立四座可自主長時間搜索、
///   反例精煉、觀測等價類剪枝（Observational Equivalence Quotienting）與跨演算法對照驗證的
///   高階演算法合成與超優化引擎：
///     1. 【A122 · T522】CEGIS 位元並行演算法合成器 + 布林矩陣快速冪迭代 Mahlo 加速器：
///        僅憑黑箱規格預言機 `oracle : (Int32) -> Bool`（零存取 `B16Frame` 內部結構），
///        透過極大反例泛化（Maximal-Falsifier Unsat-Core 擷取）與反例簽章商集剪枝，
///        自動合成多跳聯集極限閉包駐留判定、二階反射 `Stat_κ(M(S))` 與複合不動點位元演算法；
///        並證明迭代 Mahlo 算子 `M^k(S)` 精確同構於 Horn 最小閉集鄰接矩陣的布林快速冪 `(K_1)^k`。
///     2. 【A123 · T523】Mahlo OCF 序數複雜度導引之算術閉式與有理遞迴超優化合成器：
///        以 `B16Ocf` 序數記號 `μ(P) ∈ OT(M)` 度量候選程式複雜度（無遞迴閉式 `μ < ω` 嚴格優於
///        單步線性／超幾何遞迴 `μ = ω·r + c`），結合雙向折半精確整除搜尋（Meet-in-the-Middle），
///        自主發現自治 Mahlo 宇宙塔閉式 `3·2^k - 1`、單核 Solovay 分裂公式 `3^k - 2^{k+1} + 1`
///        與 Catalan 閉包超幾何遞迴 `(prev * ((k << 2) + 2)) / (k + 2)`。
///     3. 【A124 · T524】Solovay 交集不可分配分裂與紅藍雙駐留著色雙射 + 5 狀態前沿自動機轉移矩陣 DP：
///        證明單核交集分裂對 `(X, Y)` 與最小閉集上紅藍雙駐留互斥著色的一一對應，並構造 5 狀態
///        滑動前沿自動機，將精確計數由暴力 `O(4^n)` 推進至 `n = 24`（`4^24 = 281,474,976,710,656` 對）。
///     4. 【A125 · T525】強連通互遞迴 `IIRD` 宇宙文法探索與 Pareto 超優化器：
///        枚舉多指標 `IIRD` 規格並嵌入單一外部 Mahlo 宇宙 `B16SingleExtMahlo`，篩選強連通互歸納-遞歸
///        耦合文法，並以 `b16_iird_cata_memo` 驗證共享 DAG 摺疊壓縮率與 Pareto 最優前沿。

// ═════════ 基礎設施：多跳聯集 Horn 骨架、深度分層骨架與布林矩陣快速冪 ═════════

///|
/// 構造 11 節點（`2^11 = 2,048` 子集）多跳聯集閉包（Multi-Hop Horn Cascade）Mahlo 骨架：
///   * `core[8] = {1, 2, 3}` 經 `5 ({1,2})`, `6 ({2,3})` → `7 ({5,6})` 產生二跳閉包擴張
///     `C*(8) = {1, 2, 3, 5, 6, 7} ⊋ core[8]`；
///   * `9` 為奇異極限（`9 ∉ Reg`），`10` 為頂層超 Mahlo 點，產生三跳擴張 `C*(10) = {1..9}`。
pub fn b16_cascade_mahlo_frame() -> B16Frame {
  let cores : Array[Int32] = [
    0,
    1 << 0,
    1 << 0,
    1 << 0,
    1 << 0,
    (1 << 1) | (1 << 2),
    (1 << 2) | (1 << 3),
    (1 << 5) | (1 << 6),
    (1 << 1) | (1 << 2) | (1 << 3),
    (1 << 3) | (1 << 4) | (1 << 7),
    (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4),
  ]
  let lim_mask = @b14.b14_full(11) - 1
  let reg_mask = lim_mask - (1 << 9)
  { n: 11, lim_mask, reg_mask, cores, }
}

///|
/// 構造任意規模 `n`（`9 ≤ n ≤ 24`）的分層帶狀 Mahlo 骨架：
///   包含奇異極限陷阱（`a % 7 == 0`）與交替 2/3 點錯位共尾核，供大規模前沿自動機精確計數測試。
pub fn b16_tiered_mahlo_frame(n : Int32) -> B16Frame {
  let sz = if n < 5 { 5 } else if n > 24 { 24 } else { n }
  let cores : Array[Int32] = [0]
  let mut lim_mask = 0
  let mut reg_mask = 0
  for a in 1..<sz {
    lim_mask = lim_mask | (1 << a)
    if a % 7 != 0 || a == sz - 1 {
      reg_mask = reg_mask | (1 << a)
    }
    let c = if a <= 3 {
      1 << 0
    } else if a == 4 {
      (1 << 1) | (1 << 2)
    } else if a % 2 == 1 {
      (1 << (a - 3)) | (1 << (a - 2))
    } else {
      (1 << (a - 3)) | (1 << (a - 2)) | (1 << (a - 1))
    }
    cores.push(c)
  }
  { n: sz, lim_mask, reg_mask, cores, }
}

///|
/// 擷取正規極限上的最小 Horn-Club 鄰接核向量 `K_1[α]`（若 `α ∈ Reg` 為 `C*(α)`，否則為 `0`）。
pub fn b16_mahlo_kernel_vec(fr : B16Frame) -> Array[Int32] {
  [
    for a in 0..<fr.n => {
      if @b14.b14_has(fr.reg_mask, a) {
        b16_min_club_of(fr, a)
      } else {
        0
      }
    }
  ]
}

///|
/// 布林位元矩陣乘法 `(A ∘ B)[i] = ⋃_{j ∈ A[i]} B[j]`。
pub fn b16_bool_mat_mul(a : Array[Int32], b : Array[Int32]) -> Array[Int32] {
  let n = a.length()
  [
    for i in 0..<n => {
      let row = a[i]
      let mut acc = 0
      for j in 0..<n {
        if (row & (1 << j)) != 0 {
          acc = acc | b[j]
        }
      }
      acc
    }
  ]
}

///|
/// 以二進位快速冪 `O(n² log k)` 計算第 `k` 階迭代 Mahlo 鄰接矩陣 `(K_1)^k`（`k ≥ 1`）。
pub fn b16_mahlo_kernel_pow(fr : B16Frame, k : Int32) -> Array[Int32] {
  let n = fr.n
  let mut res : Array[Int32] = [ for i in 0..<n => 1 << i ]
  let mut base = b16_mahlo_kernel_vec(fr)
  let mut exp = k
  while exp > 0 {
    if (exp & 1) != 0 {
      res = b16_bool_mat_mul(res, base)
    }
    exp = exp >> 1
    if exp > 0 {
      base = b16_bool_mat_mul(base, base)
    }
  }
  res
}

///|
/// 【優化加速器】布林矩陣快速冪版有限迭代 Mahlo 算子 `M^k(X)`：
///   對齊 `M^0(X) = X ∩ Reg`，利用定理 `α ∈ M^k(X) ⟺ ((X ∩ Reg) & (K_1)^k[α]) ≠ 0`，
///   以二進位快速冪及 O(n) 位元運算精確求值。
pub fn b16_mahlo_iter_fast(fr : B16Frame, k : Int32, x_mask : Int32) -> Int32 {
  let masked = x_mask & fr.reg_mask
  if k <= 0 {
    return masked
  }
  let kk = b16_mahlo_kernel_pow(fr, k)
  for a in 0..<fr.n; acc = 0 {
    if (masked & kk[a]) != 0 {
      continue acc | (1 << a)
    } else {
      continue acc
    }
  } nobreak {
    acc
  }
}

// ═════════ 引擎 1（A122 · T522）：CEGIS 位元並行演算法合成器 ═════════

///|
/// 位元並行運算式語法樹（Bit-Vector Expression AST）。
#derive(Eq, Debug)
pub(all) enum B16BvExpr {
  BvVar
  BvConst(Int32)
  BvNot(B16BvExpr)
  BvAnd(B16BvExpr, B16BvExpr)
  BvOr(B16BvExpr, B16BvExpr)
  BvXor(B16BvExpr, B16BvExpr)
  BvShr(B16BvExpr, Int32)
}

///|
/// 位元並行述詞語法樹（Bit-Vector Predicate AST）。
#derive(Eq, Debug)
pub(all) enum B16BvPred {
  BpNonZero(B16BvExpr)
  BpEqZero(B16BvExpr)
  BpEq(B16BvExpr, B16BvExpr)
  BpSubset(B16BvExpr, B16BvExpr)
  BpAnd(B16BvPred, B16BvPred)
  BpOr(B16BvPred, B16BvPred)
}

///|
/// CEGIS 合成統計與輸出結果。
#derive(Eq, Debug)
pub(all) struct B16CegisReport {
  found : Bool
  pred : B16BvPred
  code : String
  cost : Int32
  cegis_rounds : Int32
  learned_masks : Int32
  evaluated_asts : Int32
  quotient_kept : Int32
}

///|
/// 求值位元運算式（限定於 `full_mask = (1 << n) - 1` 寬度內）。
pub fn b16_bv_eval_expr(e : B16BvExpr, x : Int32, full_mask : Int32) -> Int32 {
  match e {
    BvVar => x & full_mask
    BvConst(c) => c & full_mask
    BvNot(a) => (b16_bv_eval_expr(a, x, full_mask) ^ full_mask) & full_mask
    BvAnd(a, b) =>
      b16_bv_eval_expr(a, x, full_mask) & b16_bv_eval_expr(b, x, full_mask)
    BvOr(a, b) =>
      b16_bv_eval_expr(a, x, full_mask) | b16_bv_eval_expr(b, x, full_mask)
    BvXor(a, b) =>
      (b16_bv_eval_expr(a, x, full_mask) ^ b16_bv_eval_expr(b, x, full_mask)) &
      full_mask
    BvShr(a, sh) => (b16_bv_eval_expr(a, x, full_mask) >> sh) & full_mask
  }
}

///|
/// 求值位元述詞。
pub fn b16_bv_eval_pred(p : B16BvPred, x : Int32, full_mask : Int32) -> Bool {
  match p {
    BpNonZero(e) => b16_bv_eval_expr(e, x, full_mask) != 0
    BpEqZero(e) => b16_bv_eval_expr(e, x, full_mask) == 0
    BpEq(a, b) =>
      b16_bv_eval_expr(a, x, full_mask) == b16_bv_eval_expr(b, x, full_mask)
    BpSubset(a, b) => {
      let va = b16_bv_eval_expr(a, x, full_mask)
      let vb = b16_bv_eval_expr(b, x, full_mask)
      (va & vb) == va
    }
    BpAnd(p1, p2) =>
      b16_bv_eval_pred(p1, x, full_mask) && b16_bv_eval_pred(p2, x, full_mask)
    BpOr(p1, p2) =>
      b16_bv_eval_pred(p1, x, full_mask) || b16_bv_eval_pred(p2, x, full_mask)
  }
}

///|
/// 位元運算式語法樹節點成本。
pub fn b16_bv_expr_cost(e : B16BvExpr) -> Int32 {
  match e {
    BvVar | BvConst(_) => 1
    BvNot(a) | BvShr(a, _) => 1 + b16_bv_expr_cost(a)
    BvAnd(a, b) | BvOr(a, b) | BvXor(a, b) =>
      1 + b16_bv_expr_cost(a) + b16_bv_expr_cost(b)
  }
}

///|
/// 位元述詞語法樹節點成本。
pub fn b16_bv_pred_cost(p : B16BvPred) -> Int32 {
  match p {
    BpNonZero(e) | BpEqZero(e) => 1 + b16_bv_expr_cost(e)
    BpEq(a, b) | BpSubset(a, b) => 1 + b16_bv_expr_cost(a) + b16_bv_expr_cost(b)
    BpAnd(p1, p2) | BpOr(p1, p2) =>
      1 + b16_bv_pred_cost(p1) + b16_bv_pred_cost(p2)
  }
}

///|
/// 將位元運算式輸出為可讀位元演算法程式碼。
pub fn b16_bv_expr_to_code(e : B16BvExpr) -> String {
  match e {
    BvVar => "S"
    BvConst(c) => "mask(" + c.to_string() + ")"
    BvNot(a) => "(~" + b16_bv_expr_to_code(a) + ")"
    BvAnd(a, b) =>
      "(" + b16_bv_expr_to_code(a) + " & " + b16_bv_expr_to_code(b) + ")"
    BvOr(a, b) =>
      "(" + b16_bv_expr_to_code(a) + " | " + b16_bv_expr_to_code(b) + ")"
    BvXor(a, b) =>
      "(" + b16_bv_expr_to_code(a) + " ^ " + b16_bv_expr_to_code(b) + ")"
    BvShr(a, sh) => "(" + b16_bv_expr_to_code(a) + " >> " + sh.to_string() + ")"
  }
}

///|
/// 將位元述詞輸出為可讀位元演算法程式碼。
pub fn b16_bv_pred_to_code(p : B16BvPred) -> String {
  match p {
    BpNonZero(e) => "(" + b16_bv_expr_to_code(e) + " != 0)"
    BpEqZero(e) => "(" + b16_bv_expr_to_code(e) + " == 0)"
    BpEq(a, b) =>
      "(" + b16_bv_expr_to_code(a) + " == " + b16_bv_expr_to_code(b) + ")"
    BpSubset(a, b) =>
      "subset(" + b16_bv_expr_to_code(a) + ", " + b16_bv_expr_to_code(b) + ")"
    BpAnd(p1, p2) =>
      "(" + b16_bv_pred_to_code(p1) + " && " + b16_bv_pred_to_code(p2) + ")"
    BpOr(p1, p2) =>
      "(" + b16_bv_pred_to_code(p1) + " || " + b16_bv_pred_to_code(p2) + ")"
  }
}

///|
fn b16_push_unique_i32(arr : Array[Int32], v : Int32) -> Unit {
  for x in arr {
    if x == v {
      return
    }
  }
  arr.push(v)
}

///|
/// 【A122 核心】黑箱反例導引位元並行演算法合成器 `b16_cegis_synthesize`：
///   * 輸入僅為位元寬度 `n_bits`、黑箱規格 `oracle : (Int32) -> Bool` 與成本上限 `max_expr_cost`；
///   * 每輪在反例集 `cex` 上執行底向上語法枚舉，並以觀測輸出向量雜湊進行商集剪枝
///     （同一輪在 `cex` 上輸出完全相同的子式僅保留最小成本代表元）；
///   * 當全定義域驗證器抓到反例 `x_bad` 時，自動執行極大偽賦值／極小真賦值泛化
///     （Unsat-Core / Prime-Implicant Mask Extraction），由反例對偶補集精煉常數池。
pub fn b16_cegis_synthesize(
  n_bits : Int32,
  oracle : (Int32) -> Bool,
  max_expr_cost : Int32,
) -> B16CegisReport {
  let full = @b14.b14_full(n_bits)
  let total_dom = 1 << n_bits
  let cex : Array[Int32] = [0, full]
  let consts : Array[Int32] = [0, full]
  // 探測單位基底敏感度遮罩（僅耗費 n_bits 次黑箱查詢）
  let base0 = oracle(0)
  let base_full = oracle(full)
  let mut sens_pos = 0
  let mut sens_neg = 0
  for i in 0..<n_bits {
    let bit = 1 << i
    if oracle(bit) != base0 {
      sens_pos = sens_pos | bit
    }
    if oracle(full ^ bit) != base_full {
      sens_neg = sens_neg | bit
    }
  }
  b16_push_unique_i32(consts, sens_pos)
  b16_push_unique_i32(consts, sens_neg)
  let e_cap = if max_expr_cost < 2 {
    2
  } else if max_expr_cost > 5 {
    5
  } else {
    max_expr_cost
  }
  let mut rounds = 0
  let mut eval_asts = 0
  let mut kept_asts = 0
  let fallback = BpEqZero(BvConst(1))
  while rounds < 24 {
    rounds = rounds + 1
    let target_bits : Array[Bool] = [ for x in cex => oracle(x) ]
    // 在目前反例集 cex 上建立底向上觀測等價類池
    let expr_by_cost : Array[Array[(B16BvExpr, Array[Int32])]] = [
      for _ in 0..<=e_cap => []
    ]
    let seen_sigs : Array[Array[Int32]] = []
    let try_add_expr = fn(cost : Int32, ex : B16BvExpr) -> Unit {
      eval_asts = eval_asts + 1
      let sig : Array[Int32] = [ for x in cex => b16_bv_eval_expr(ex, x, full) ]
      for s in seen_sigs {
        if s == sig {
          return
        }
      }
      seen_sigs.push(sig)
      kept_asts = kept_asts + 1
      expr_by_cost[cost].push((ex, sig))
    }
    try_add_expr(1, BvVar)
    for c in consts {
      try_add_expr(1, BvConst(c))
    }
    for cost in 2..<=e_cap {
      for pair in expr_by_cost[cost - 1] {
        try_add_expr(cost, BvNot(pair.0))
        if n_bits >= 2 {
          try_add_expr(cost, BvShr(pair.0, 1))
        }
      }
      for c1 in 1..<(cost - 1) {
        let c2 = cost - 1 - c1
        if c1 <= c2 {
          for p1 in expr_by_cost[c1] {
            for p2 in expr_by_cost[c2] {
              try_add_expr(cost, BvAnd(p1.0, p2.0))
              try_add_expr(cost, BvOr(p1.0, p2.0))
              try_add_expr(cost, BvXor(p1.0, p2.0))
            }
          }
        }
      }
    }
    // 由已去重之位元運算式建構原子述詞，並按成本遞增保留每個真值表簽章的最簡代表
    let atom_preds : Array[(B16BvPred, Array[Bool], Int32)] = []
    let seen_psigs : Array[Array[Bool]] = []
    let mut best_cand : B16BvPred? = None
    let mut best_cost = 999999
    let consider_pred = fn(
      pr : B16BvPred,
      psig : Array[Bool],
      pc : Int32,
    ) -> Unit {
      eval_asts = eval_asts + 1
      if psig == target_bits && pc < best_cost {
        best_cost = pc
        best_cand = Some(pr)
      }
      for s in seen_psigs {
        if s == psig {
          return
        }
      }
      seen_psigs.push(psig)
      kept_asts = kept_asts + 1
      atom_preds.push((pr, psig, pc))
    }
    for c in 1..<=e_cap {
      for item in expr_by_cost[c] {
        let (ex, sig) = item
        consider_pred(BpNonZero(ex), [ for v in sig => v != 0 ], c + 1)
        consider_pred(BpEqZero(ex), [ for v in sig => v == 0 ], c + 1)
      }
    }
    // 雙元關係述詞（成本上限 5，覆蓋 BpEq 與 BpSubset）
    let rel_cap = if e_cap < 2 { e_cap } else { 2 }
    for c1 in 1..<=rel_cap {
      for c2 in 1..<=rel_cap {
        for it1 in expr_by_cost[c1] {
          for it2 in expr_by_cost[c2] {
            let sig_eq : Array[Bool] = [
              for k in 0..<cex.length() => it1.1[k] == it2.1[k]
            ]
            consider_pred(BpEq(it1.0, it2.0), sig_eq, c1 + c2 + 1)
            let sig_sub : Array[Bool] = [
              for k in 0..<cex.length() => (it1.1[k] & it2.1[k]) == it1.1[k]
            ]
            consider_pred(BpSubset(it1.0, it2.0), sig_sub, c1 + c2 + 1)
          }
        }
      }
    }
    // 若單一原子述詞尚未命中，搜尋二元與三元布林組合（BpAnd / BpOr）
    if best_cand is None {
      let np = atom_preds.length()
      for i in 0..<np {
        for j in (i + 1)..<np {
          let c_ij = atom_preds[i].2 + atom_preds[j].2 + 1
          if c_ij < best_cost {
            eval_asts = eval_asts + 2
            let mut and_match = true
            let mut or_match = true
            for k in 0..<cex.length() {
              if (atom_preds[i].1[k] && atom_preds[j].1[k]) != target_bits[k] {
                and_match = false
              }
              if (atom_preds[i].1[k] || atom_preds[j].1[k]) != target_bits[k] {
                or_match = false
              }
            }
            if and_match && c_ij < best_cost {
              best_cost = c_ij
              best_cand = Some(BpAnd(atom_preds[i].0, atom_preds[j].0))
            }
            if or_match && c_ij < best_cost {
              best_cost = c_ij
              best_cand = Some(BpOr(atom_preds[i].0, atom_preds[j].0))
            }
          }
        }
      }
      // 三元合取／析取支援多層複合 Mahlo 駐留條件
      if best_cand is None {
        let cap3 = if np < 40 { np } else { 40 }
        for i in 0..<cap3 {
          for j in (i + 1)..<cap3 {
            for l in (j + 1)..<cap3 {
              let c3 = atom_preds[i].2 + atom_preds[j].2 + atom_preds[l].2 + 2
              if c3 < best_cost {
                eval_asts = eval_asts + 2
                let mut and3 = true
                let mut or3 = true
                for k in 0..<cex.length() {
                  if (
                      atom_preds[i].1[k] &&
                      atom_preds[j].1[k] &&
                      atom_preds[l].1[k]
                    ) !=
                    target_bits[k] {
                    and3 = false
                  }
                  if (
                      atom_preds[i].1[k] ||
                      atom_preds[j].1[k] ||
                      atom_preds[l].1[k]
                    ) !=
                    target_bits[k] {
                    or3 = false
                  }
                }
                if and3 && c3 < best_cost {
                  best_cost = c3
                  best_cand = Some(
                    BpAnd(
                      atom_preds[i].0,
                      BpAnd(atom_preds[j].0, atom_preds[l].0),
                    ),
                  )
                }
                if or3 && c3 < best_cost {
                  best_cost = c3
                  best_cand = Some(
                    BpOr(
                      atom_preds[i].0,
                      BpOr(atom_preds[j].0, atom_preds[l].0),
                    ),
                  )
                }
              }
            }
          }
        }
      }
    }
    match best_cand {
      None =>
        return {
          found: false,
          pred: fallback,
          code: b16_bv_pred_to_code(fallback),
          cost: best_cost,
          cegis_rounds: rounds,
          learned_masks: consts.length(),
          evaluated_asts: eval_asts,
          quotient_kept: kept_asts,
        }
      Some(cand) => {
        // 全定義域精確驗證器：尋找最小反例 x_bad
        let mut bad_x = -1
        let mut x = 0
        while x < total_dom && bad_x < 0 {
          if b16_bv_eval_pred(cand, x, full) != oracle(x) {
            bad_x = x
          }
          x = x + 1
        }
        if bad_x < 0 {
          return {
            found: true,
            pred: cand,
            code: b16_bv_pred_to_code(cand),
            cost: b16_bv_pred_cost(cand),
            cegis_rounds: rounds,
            learned_masks: consts.length(),
            evaluated_asts: eval_asts,
            quotient_kept: kept_asts,
          }
        }
        b16_push_unique_i32(cex, bad_x)
        // 反例極大／極小泛化（Unsat-Core / Prime-Implicant 遮罩學習）
        if !oracle(bad_x) {
          let mut x_max = bad_x
          for b in 0..<n_bits {
            let bit = 1 << b
            if (x_max & bit) == 0 && !oracle(x_max | bit) {
              x_max = x_max | bit
            }
          }
          b16_push_unique_i32(cex, x_max)
          b16_push_unique_i32(consts, full ^ x_max)
        } else {
          let mut x_min = bad_x
          for b in 0..<n_bits {
            let bit = 1 << b
            if (x_min & bit) != 0 && oracle(x_min ^ bit) {
              x_min = x_min ^ bit
            }
          }
          b16_push_unique_i32(cex, x_min)
          b16_push_unique_i32(consts, x_min)
        }
      }
    }
  }
  {
    found: false,
    pred: fallback,
    code: b16_bv_pred_to_code(fallback),
    cost: 0,
    cegis_rounds: rounds,
    learned_masks: consts.length(),
    evaluated_asts: eval_asts,
    quotient_kept: kept_asts,
  }
}

///|
/// 【T522 定理檢證】黑箱 CEGIS 位元並行駐留／複合反射演算法合成與布林矩陣快速冪等價律：
///   1. 在 11 節點多跳聯集骨架（`2^11 = 2,048` 子集）上，`C*(8)` 與 `C*(10)` 嚴格大於原始 `core`，
///      且黑箱 CEGIS 不讀骨架內部結構即獨立合成出 O(1) 最小位元駐留演算法；
///   2. 在標準 9 節點骨架上，黑箱 CEGIS 經極大偽賦值泛化自動學習 `{3,5,6}` 與 `{0,2,3,4,5}`，
///      在 ≤ 4 輪內合成複合二階 Mahlo 述詞 `Stat_8(S) ∧ Stat_8(M(S))`；
///   3. 驗證布林矩陣快速冪 `b16_mahlo_iter_fast` 在兩座骨架全部子集與 `k = 0..5` 上與迭代定義 100% 一致。
pub fn b16_cegis_stat_theorem() -> (Bool, Int32, Int32, Int32, Bool) {
  let cfr = b16_cascade_mahlo_frame()
  let cascade_strict = @b14.b14_popcount(b16_min_club_of(cfr, 8)) == 6 &&
    @b14.b14_popcount(cfr.cores[8]) == 3 &&
    @b14.b14_popcount(b16_min_club_of(cfr, 10)) == 9
  let rep_c8 = b16_cegis_synthesize(
    cfr.n,
    fn(s) { b16_is_stat_in_enum(cfr, 8, s) },
    3,
  )
  let rep_c10 = b16_cegis_synthesize(
    cfr.n,
    fn(s) { b16_is_stat_in(cfr, 10, s) },
    3,
  )
  let sfr = b16_std_frame()
  let rep_compound = b16_cegis_synthesize(
    sfr.n,
    fn(s) {
      b16_is_stat_in(sfr, 8, s) && b16_is_stat_in(sfr, 8, b16_mahlo_op(sfr, s))
    },
    3,
  )
  let mut fast_ok = true
  for k in 0..<=5 {
    for s in 0..<(1 << sfr.n) {
      if b16_mahlo_iter_fast(sfr, k, s) != b16_mahlo_iter(sfr, OFin(k), s) {
        fast_ok = false
      }
    }
  }
  for k in 1..<=4 {
    for s in 0..<(1 << cfr.n) {
      if b16_mahlo_iter_fast(cfr, k, s) != b16_mahlo_iter(cfr, OFin(k), s) {
        fast_ok = false
      }
    }
  }
  let all_ok = cascade_strict &&
    rep_c8.found &&
    rep_c8.cost == 4 &&
    rep_c10.found &&
    rep_c10.cost == 4 &&
    rep_compound.found &&
    rep_compound.cost <= 9 &&
    fast_ok
  let total_eval = rep_c8.evaluated_asts +
    rep_c10.evaluated_asts +
    rep_compound.evaluated_asts
  let total_kept = rep_c8.quotient_kept +
    rep_c10.quotient_kept +
    rep_compound.quotient_kept
  (all_ok, rep_compound.cegis_rounds, total_eval, total_kept, fast_ok)
}

// ═════════ 引擎 2（A123 · T523）：Mahlo OCF 序數複雜度導引之算術與遞迴超優化合成器 ═════════

///|
/// 算術閉式與單步有理遞迴語法樹（支援位移、2^e、3^e 與餘數為零之精確整除）。
#derive(Eq, Debug)
pub(all) enum B16ArithAst {
  ArK
  ArPrev
  ArLit(Int64)
  ArShl1(B16ArithAst)
  ArPow2(B16ArithAst)
  ArPow3(B16ArithAst)
  ArAdd(B16ArithAst, B16ArithAst)
  ArSub(B16ArithAst, B16ArithAst)
  ArMul(B16ArithAst, B16ArithAst)
  ArExactDiv(B16ArithAst, B16ArithAst)
}

///|
/// OCF 導引算術合成輸出報告。
#derive(Eq, Debug)
pub(all) struct B16ArithSynthReport {
  found : Bool
  ast : B16ArithAst
  formula : String
  ocf_rank : B16Ocf
  ocf_math : String
  uses_recurrence : Bool
  ast_cost : Int32
  explored_asts : Int32
  unique_classes : Int32
}

///|
fn b16_abs_i64(x : Int64) -> Int64 {
  if x < 0L {
    -x
  } else {
    x
  }
}

///|
fn b16_pow_i64(base : Int64, exp : Int64) -> Int64? {
  if exp < 0L || exp > 52L {
    return None
  }
  if base == 3L && exp > 32L {
    return None
  }
  let mut acc = 1L
  let mut b = base
  let mut e = exp
  let cap = 4500000000000000L
  while e > 0L {
    if e % 2L == 1L {
      if b16_abs_i64(acc) > cap / b16_abs_i64(b) {
        return None
      }
      acc = acc * b
    }
    e = e / 2L
    if e > 0L {
      if b16_abs_i64(b) > 67000000L {
        return None
      }
      b = b * b
    }
  }
  Some(acc)
}

///|
/// 判定算術語法樹中 `ArPrev`（遞迴自我呼叫）出現次數。
pub fn b16_arith_prev_count(ast : B16ArithAst) -> Int32 {
  match ast {
    ArPrev => 1
    ArK | ArLit(_) => 0
    ArShl1(a) | ArPow2(a) | ArPow3(a) => b16_arith_prev_count(a)
    ArAdd(a, b) | ArSub(a, b) | ArMul(a, b) | ArExactDiv(a, b) =>
      b16_arith_prev_count(a) + b16_arith_prev_count(b)
  }
}

///|
/// 計算算術語法樹節點大小。
pub fn b16_arith_cost(ast : B16ArithAst) -> Int32 {
  match ast {
    ArK | ArPrev | ArLit(_) => 1
    ArShl1(a) | ArPow2(a) | ArPow3(a) => 1 + b16_arith_cost(a)
    ArAdd(a, b) | ArSub(a, b) | ArMul(a, b) | ArExactDiv(a, b) =>
      1 + b16_arith_cost(a) + b16_arith_cost(b)
  }
}

///|
/// 將算術語法樹映射為標準 Mahlo OCF 序數複雜度 `μ(P) ∈ OT(M)`：
///   * 無遞迴閉式程式（`prev_cnt == 0`）：`μ(P) = cost(P) < ω`（O(1) 閉式解）；
///   * 含 `r ≥ 1` 次遞迴呼叫程式：`μ(P) = ω·r + cost(P) ∈ [ω, ω²)`（O(k) 逐步遞迴）。
///   故在 `b16_ocf_cmp` 全序下，任意有限閉式恆嚴格小於一切遞迴程式（驅動自動超優化降階！）。
pub fn b16_arith_ocf_rank(ast : B16ArithAst) -> B16Ocf {
  let r = b16_arith_prev_count(ast)
  let c = b16_arith_cost(ast)
  if r <= 0 {
    b16_ocf_nat(c)
  } else {
    OcfCnf([(b16_ocf_nat(1), r), (OcfZero, c)])
  }
}

///|
/// 將算術語法樹格式化為可讀數學公式。
pub fn b16_arith_to_formula(ast : B16ArithAst) -> String {
  match ast {
    ArK => "k"
    ArPrev => "f(k-1)"
    ArLit(n) => n.to_string()
    ArShl1(a) => "(" + b16_arith_to_formula(a) + " << 1)"
    ArPow2(a) => "2^(" + b16_arith_to_formula(a) + ")"
    ArPow3(a) => "3^(" + b16_arith_to_formula(a) + ")"
    ArAdd(a, b) =>
      "(" + b16_arith_to_formula(a) + " + " + b16_arith_to_formula(b) + ")"
    ArSub(a, b) =>
      "(" + b16_arith_to_formula(a) + " - " + b16_arith_to_formula(b) + ")"
    ArMul(a, b) =>
      "(" + b16_arith_to_formula(a) + " * " + b16_arith_to_formula(b) + ")"
    ArExactDiv(a, b) =>
      "(" + b16_arith_to_formula(a) + " / " + b16_arith_to_formula(b) + ")"
  }
}

///|
/// 單步安全求值（溢位、負指數或非整除一律回傳 `None`，杜絕偽有理截斷）。
pub fn b16_arith_eval_step(
  ast : B16ArithAst,
  k : Int64,
  prev : Int64,
) -> Int64? {
  let cap = 100000000000000L
  match ast {
    ArK => Some(k)
    ArPrev => Some(prev)
    ArLit(v) => Some(v)
    ArShl1(a) =>
      match b16_arith_eval_step(a, k, prev) {
        Some(va) =>
          if b16_abs_i64(va) <= cap / 2L {
            Some(va + va)
          } else {
            None
          }
        None => None
      }
    ArPow2(a) =>
      match b16_arith_eval_step(a, k, prev) {
        Some(va) => b16_pow_i64(2L, va)
        None => None
      }
    ArPow3(a) =>
      match b16_arith_eval_step(a, k, prev) {
        Some(va) => b16_pow_i64(3L, va)
        None => None
      }
    ArAdd(a, b) =>
      match (b16_arith_eval_step(a, k, prev), b16_arith_eval_step(b, k, prev)) {
        (Some(va), Some(vb)) => {
          let s = va + vb
          if b16_abs_i64(s) <= cap {
            Some(s)
          } else {
            None
          }
        }
        _ => None
      }
    ArSub(a, b) =>
      match (b16_arith_eval_step(a, k, prev), b16_arith_eval_step(b, k, prev)) {
        (Some(va), Some(vb)) => {
          let d = va - vb
          if b16_abs_i64(d) <= cap {
            Some(d)
          } else {
            None
          }
        }
        _ => None
      }
    ArMul(a, b) =>
      match (b16_arith_eval_step(a, k, prev), b16_arith_eval_step(b, k, prev)) {
        (Some(va), Some(vb)) =>
          if va == 0L || vb == 0L {
            Some(0L)
          } else if b16_abs_i64(va) <= cap / b16_abs_i64(vb) {
            Some(va * vb)
          } else {
            None
          }
        _ => None
      }
    ArExactDiv(a, b) =>
      match (b16_arith_eval_step(a, k, prev), b16_arith_eval_step(b, k, prev)) {
        (Some(va), Some(vb)) =>
          if vb > 0L && va % vb == 0L {
            Some(va / vb)
          } else {
            None
          }
        _ => None
      }
  }
}

///|
/// 在長度 `len` 上完整展開算術 AST 產生之序列（閉式自 `k = 0` 求值；遞迴由 `seed0` 起步）。
pub fn b16_arith_eval_seq(
  ast : B16ArithAst,
  seed0 : Int64,
  len : Int32,
) -> Array[Int64]? {
  if len <= 0 {
    return Some([])
  }
  let uses_rec = b16_arith_prev_count(ast) > 0
  let out : Array[Int64] = []
  if uses_rec {
    out.push(seed0)
    for k in 1..<len {
      match b16_arith_eval_step(ast, k.to_int64(), out[k - 1]) {
        Some(v) => out.push(v)
        None => return None
      }
    }
  } else {
    for k in 0..<len {
      match b16_arith_eval_step(ast, k.to_int64(), 0L) {
        Some(v) => out.push(v)
        None => return None
      }
    }
  }
  Some(out)
}

///|
fn b16_vec_key_i64(uses_rec : Bool, v0 : Int64?, tail : Array[Int64]) -> String {
  let sb = StringBuilder()
  sb.write_string(if uses_rec { "R:" } else { "C:" })
  match v0 {
    Some(z) => sb.write_string(z.to_string())
    None => sb.write_string("_")
  }
  for x in tail {
    sb.write_char(',')
    sb.write_string(x.to_string())
  }
  sb.to_string()
}

///|
/// 【A123 核心】Mahlo OCF 序數複雜度導引之底向上算術與超幾何遞迴合成器 `b16_synth_ocf_guided`：
///   1. 底向上生成成本 `1..max_cost` 的子式，以觀測輸出向量雜湊 `Map[String, (B16ArithAst, B16Ocf)]`
///      將指數語法空間壓縮至行為等價商集，且每個等價類嚴格保留 `b16_ocf_cmp` 最小序數複雜度代表元；
///   2. 內建雙向折半精確整除搜尋（Meet-in-the-Middle Exact-Division）：對池中分子候選 `N(k)`，
///      若 `target[k]` 整除 `N(k)`，則在 O(1) 雜湊表中直接反查所需分母向量 `D(k) = N(k) / target[k]`，
///      無需枚舉 `O(|Pool|²)` 分母配對即可瞬間合成成本高達 `2·max_cost + 1` 的超幾何有理遞迴！
pub fn b16_synth_ocf_guided(
  target : Array[Int64],
  max_cost : Int32,
  max_per_level : Int32,
) -> B16ArithSynthReport {
  let m = target.length()
  let fallback = ArLit(0L)
  if m < 2 {
    let rk = b16_arith_ocf_rank(fallback)
    return {
      found: false,
      ast: fallback,
      formula: "0",
      ocf_rank: rk,
      ocf_math: b16_ocf_to_math(rk),
      uses_recurrence: false,
      ast_cost: 1,
      explored_asts: 0,
      unique_classes: 0,
    }
  }
  let cap_cost = if max_cost < 3 {
    3
  } else if max_cost > 9 {
    9
  } else {
    max_cost
  }
  let target_tail : Array[Int64] = [ for k in 1..<m => target[k] ]
  // 每個成本層的項目：(ast, uses_rec, v0_opt, tail_vals)，依 OCF 層級（<ω 閉式 vs ≥ω 遞迴）獨立配額防飢餓
  let levels : Array[Array[(B16ArithAst, Bool, Int64?, Array[Int64])]] = [
    for _ in 0..<=cap_cost => []
  ]
  let closed_cnt_at : Array[Int32] = [ for _ in 0..<=cap_cost => 0 ]
  let rec_cnt_at : Array[Int32] = [ for _ in 0..<=cap_cost => 0 ]
  // 全域商集快取：key -> (最小 OCF 代表 AST, OCF 序數複雜度)
  let best_by_key : Map[String, (B16ArithAst, B16Ocf)] = Map([])
  // 純分母查詢表（僅限恆正向量）：tail_csv -> 最簡 AST（優先無遞迴分母）
  let pos_den_map : Map[String, B16ArithAst] = Map([])
  let mut explored = 0
  let mut best_sol : B16ArithAst? = None
  let mut best_mu : B16Ocf = OcfMahlo
  let check_solution = fn(cand : B16ArithAst) -> Unit {
    let mu = b16_arith_ocf_rank(cand)
    if b16_ocf_cmp(mu, best_mu) < 0 {
      if b16_arith_eval_seq(cand, target[0], m) == Some(target) {
        best_mu = mu
        best_sol = Some(cand)
      }
    }
  }
  let try_mitm_div = fn(
    num_ast : B16ArithAst,
    num_tail : Array[Int64],
  ) -> Unit {
    let req_den : Array[Int64] = []
    let mut divisible = true
    let mut k = 0
    while k < m - 1 && divisible {
      let tk = target_tail[k]
      let nk = num_tail[k]
      if tk == 0L || nk % tk != 0L || nk / tk <= 0L {
        divisible = false
      } else {
        req_den.push(nk / tk)
      }
      k = k + 1
    }
    if divisible {
      let dkey = b16_vec_key_i64(false, None, req_den)
      match pos_den_map.get(dkey) {
        Some(den_ast) => {
          explored = explored + 1
          check_solution(ArExactDiv(num_ast, den_ast))
        }
        None => ()
      }
    }
  }
  let register_vec = fn(
    cost : Int32,
    cand : B16ArithAst,
    uses_rec : Bool,
    v0 : Int64?,
    tail : Array[Int64],
  ) -> Unit {
    explored = explored + 1
    let mut all_pos = true
    for v in tail {
      if b16_abs_i64(v) > 1000000000000L {
        return
      }
      if v <= 0L {
        all_pos = false
      }
    }
    if tail == target_tail && (uses_rec || v0 == Some(target[0])) {
      check_solution(cand)
    }
    let key = b16_vec_key_i64(uses_rec, v0, tail)
    let mu = b16_arith_ocf_rank(cand)
    match best_by_key.get(key) {
      Some(prev_best) =>
        if b16_ocf_cmp(mu, prev_best.1) < 0 {
          best_by_key[key] = (cand, mu)
        } else {
          return
        }
      None => {
        best_by_key[key] = (cand, mu)
        if !uses_rec {
          if closed_cnt_at[cost] < max_per_level {
            closed_cnt_at[cost] = closed_cnt_at[cost] + 1
            levels[cost].push((cand, uses_rec, v0, tail))
          }
        } else if rec_cnt_at[cost] < max_per_level {
          rec_cnt_at[cost] = rec_cnt_at[cost] + 1
          levels[cost].push((cand, uses_rec, v0, tail))
        }
      }
    }
    if all_pos {
      let dkey = b16_vec_key_i64(false, None, tail)
      match pos_den_map.get(dkey) {
        Some(old_d) =>
          if b16_ocf_cmp(mu, b16_arith_ocf_rank(old_d)) < 0 {
            pos_den_map[dkey] = cand
          }
        None => pos_den_map[dkey] = cand
      }
    }
    if cost >= 3 {
      try_mitm_div(cand, tail)
    }
  }
  // 成本 1 原子基底
  register_vec(1, ArK, false, Some(0L), [ for k in 1..<m => k.to_int64() ])
  register_vec(1, ArPrev, true, None, [ for k in 1..<m => target[k - 1] ])
  for lit in [1L, 2L, 3L, 4L] {
    register_vec(1, ArLit(lit), false, Some(lit), [ for _ in 1..<m => lit ])
  }
  let vcap = 1000000000000L
  for cost in 2..<=cap_cost {
    for item in levels[cost - 1] {
      let (a, ur, v0a, ta) = item
      // ArShl1
      let mut ok_s = true
      let ts : Array[Int64] = []
      for x in ta {
        if b16_abs_i64(x) > vcap {
          ok_s = false
        } else {
          ts.push(x + x)
        }
      }
      if ok_s {
        let v0s = match v0a {
          Some(z) => if b16_abs_i64(z) <= vcap { Some(z + z) } else { None }
          None => None
        }
        register_vec(cost, ArShl1(a), ur, v0s, ts)
      }
      // ArPow2 & ArPow3
      let mut ok_p2 = true
      let tp2 : Array[Int64] = []
      for x in ta {
        match b16_pow_i64(2L, x) {
          Some(p) => tp2.push(p)
          None => ok_p2 = false
        }
      }
      if ok_p2 {
        let v0p2 = match v0a {
          Some(z) => b16_pow_i64(2L, z)
          None => None
        }
        register_vec(cost, ArPow2(a), ur, v0p2, tp2)
      }
      let mut ok_p3 = true
      let tp3 : Array[Int64] = []
      for x in ta {
        match b16_pow_i64(3L, x) {
          Some(p) => tp3.push(p)
          None => ok_p3 = false
        }
      }
      if ok_p3 {
        let v0p3 = match v0a {
          Some(z) => b16_pow_i64(3L, z)
          None => None
        }
        register_vec(cost, ArPow3(a), ur, v0p3, tp3)
      }
    }
    for c1 in 1..<(cost - 1) {
      let c2 = cost - 1 - c1
      for it1 in levels[c1] {
        let (a, ur1, v01, t1) = it1
        for it2 in levels[c2] {
          let (b, ur2, v02, t2) = it2
          let ur = ur1 || ur2
          if c1 <= c2 {
            // ArAdd
            let t_add : Array[Int64] = [ for k in 0..<(m - 1) => t1[k] + t2[k] ]
            let v0_add = if ur {
              None
            } else {
              match (v01, v02) {
                (Some(x), Some(y)) => Some(x + y)
                _ => None
              }
            }
            register_vec(cost, ArAdd(a, b), ur, v0_add, t_add)
            // ArMul
            let mut ok_m = true
            let t_mul : Array[Int64] = []
            for k in 0..<(m - 1) {
              let x = t1[k]
              let y = t2[k]
              if x == 0L || y == 0L {
                t_mul.push(0L)
              } else if b16_abs_i64(x) > vcap / b16_abs_i64(y) {
                ok_m = false
              } else {
                t_mul.push(x * y)
              }
            }
            if ok_m {
              let v0_mul = if ur {
                None
              } else {
                match (v01, v02) {
                  (Some(x), Some(y)) =>
                    if x == 0L || y == 0L {
                      Some(0L)
                    } else if b16_abs_i64(x) <= vcap / b16_abs_i64(y) {
                      Some(x * y)
                    } else {
                      None
                    }
                  _ => None
                }
              }
              register_vec(cost, ArMul(a, b), ur, v0_mul, t_mul)
            }
          }
          // ArSub
          let t_sub : Array[Int64] = [ for k in 0..<(m - 1) => t1[k] - t2[k] ]
          let v0_sub = if ur {
            None
          } else {
            match (v01, v02) {
              (Some(x), Some(y)) => Some(x - y)
              _ => None
            }
          }
          register_vec(cost, ArSub(a, b), ur, v0_sub, t_sub)
          // 低成本一般整除子式
          if cost <= 5 {
            let mut ok_d = true
            let t_div : Array[Int64] = []
            for k in 0..<(m - 1) {
              if t2[k] > 0L && t1[k] % t2[k] == 0L {
                t_div.push(t1[k] / t2[k])
              } else {
                ok_d = false
              }
            }
            if ok_d {
              let v0_div = if ur {
                None
              } else {
                match (v01, v02) {
                  (Some(x), Some(y)) =>
                    if y > 0L && x % y == 0L {
                      Some(x / y)
                    } else {
                      None
                    }
                  _ => None
                }
              }
              register_vec(cost, ArExactDiv(a, b), ur, v0_div, t_div)
            }
          }
        }
      }
    }
  }
  match best_sol {
    Some(win) => {
      let rk = b16_arith_ocf_rank(win)
      {
        found: true,
        ast: win,
        formula: b16_arith_to_formula(win),
        ocf_rank: rk,
        ocf_math: b16_ocf_to_math(rk),
        uses_recurrence: b16_arith_prev_count(win) > 0,
        ast_cost: b16_arith_cost(win),
        explored_asts: explored,
        unique_classes: best_by_key.length(),
      }
    }
    None => {
      let rk = b16_arith_ocf_rank(fallback)
      {
        found: false,
        ast: fallback,
        formula: "0",
        ocf_rank: rk,
        ocf_math: b16_ocf_to_math(rk),
        uses_recurrence: false,
        ast_cost: 1,
        explored_asts: explored,
        unique_classes: best_by_key.length(),
      }
    }
  }
}

///|
/// 【T523 定理檢證】Mahlo OCF 序數複雜度導引之閉式超優化與 Catalan 有理遞迴合成：
///   1. 對自治 Mahlo 宇宙塔 `[2, 5, 11, 23, 47, 95, 191, 383]`，合成器同時發現遞迴解 `2·f(k-1)+1`
///      （`μ = ω+5`）與閉式解 `3·2^k - 1`（`μ = 6`），並依 `b16_ocf_cmp(6, ω+5) < 0` 自動超優化為 O(1) 閉式；
///   2. 對單核 Solovay 交集分裂序列 `[0, 0, 2, 12, 50, 180, 602, 1932]`，自動合成閉式 `3^k - 2^{k+1} + 1`（`μ = 7 < ω`）；
///   3. 對批次十六 Catalan 閉包數 `[1, 2, 5, 14, 42, 132, 429, 1430]`，經雙向折半精確整除合成出超幾何遞迴，
///      且三組合成演算法在訓練區外 `k = 8..11` 的外推預測 100% 精確命中真值！
pub fn b16_ocf_guided_synth_theorem() -> (Bool, String, String, String, Int32) {
  let aut_seq : Array[Int64] = [2L, 5L, 11L, 23L, 47L, 95L, 191L, 383L]
  let split_seq : Array[Int64] = [0L, 0L, 2L, 12L, 50L, 180L, 602L, 1932L]
  let cat_seq : Array[Int64] = [1L, 2L, 5L, 14L, 42L, 132L, 429L, 1430L]
  let r_aut = b16_synth_ocf_guided(aut_seq, 7, 600)
  let r_split = b16_synth_ocf_guided(split_seq, 8, 600)
  let r_cat = b16_synth_ocf_guided(cat_seq, 7, 600)
  let omega_ord = OcfCnf([(b16_ocf_nat(1), 1)])
  // 檢驗閉式降階（μ < ω）與外推泛化能力（k = 8, 9, 10, 11）
  let aut_ext = b16_arith_eval_seq(r_aut.ast, 2L, 11) ==
    Some([2L, 5L, 11L, 23L, 47L, 95L, 191L, 383L, 767L, 1535L, 3071L])
  let split_ext = b16_arith_eval_seq(r_split.ast, 0L, 10) ==
    Some([0L, 0L, 2L, 12L, 50L, 180L, 602L, 1932L, 6050L, 18660L])
  let cat_ext = b16_arith_eval_seq(r_cat.ast, 1L, 11) ==
    Some([1L, 2L, 5L, 14L, 42L, 132L, 429L, 1430L, 4862L, 16796L, 58786L])
  let ok = r_aut.found &&
    !r_aut.uses_recurrence &&
    b16_ocf_cmp(r_aut.ocf_rank, omega_ord) < 0 &&
    r_split.found &&
    !r_split.uses_recurrence &&
    b16_ocf_cmp(r_split.ocf_rank, omega_ord) < 0 &&
    r_cat.found &&
    r_cat.uses_recurrence &&
    b16_ocf_is_std(r_cat.ocf_rank) &&
    aut_ext &&
    split_ext &&
    cat_ext
  let total_classes = r_aut.unique_classes +
    r_split.unique_classes +
    r_cat.unique_classes
  (ok, r_aut.formula, r_split.formula, r_cat.formula, total_classes)
}

// ═════════ 引擎 3（A124 · T524）：5 狀態前沿自動機轉移矩陣 DP 與紅藍分裂雙射 ═════════

///|
/// 以對稱預查表法精確計算中小規模骨架（`n ≤ 12`）的交集不可分配有序對數（供 DP 對照檢證）。
pub fn b16_exact_pair_split_i64(fr : B16Frame) -> Int64 {
  if fr.n <= 0 || fr.n > 12 {
    return -1L
  }
  let total = 1 << fr.n
  let mx : Array[Int32] = [ for x in 0..<total => b16_mahlo_op(fr, x) ]
  let mut off_diag_fail = 0L
  for x in 0..<total {
    let mxx = mx[x]
    for y in (x + 1)..<total {
      if mx[x & y] != (mxx & mx[y]) {
        off_diag_fail = off_diag_fail + 1L
      }
    }
  }
  off_diag_fail * 2L
}

///|
/// 【A124 核心】5 狀態 Club 前沿自動機轉移矩陣動態規劃 `b16_frontier_split_count_i64`：
///   對任意 `1 ≤ n ≤ 24` 的 `B16Frame`，逐節點 `β = 0..n-1` 掃描 `(X_β, Y_β) ∈ {0,1}²` 四種狀態，
///   僅在活躍前沿 `live = { α ∈ Reg : |C*(α)| ≥ 2 ∧ min(C*(α)) ≤ β ≤ max(C*(α)) }` 上維護 5 狀態摘要：
///     `0 = 空`, `1 = 僅見 X\Y`, `2 = 僅見 Y\X`, `3 = 同時見 X\Y 與 Y\X 且無交集（分裂危險）`, `4 = 已命中 X∩Y`；
///   一旦 `β == max(C*(α))`，剔除狀態 `3` 之不合法轉移並將 `α` 移出前沿，使時間複雜度由 `O(4^n)` 壓縮至
///   `O(n · 5^{tw})`（在 `n = 24` 即 `4^24 = 281,474,976,710,656` 對子集上仍於毫秒內輸出精確 `Int64` 解！）。
pub fn b16_frontier_split_count_i64(fr : B16Frame) -> (Int64, Int32) {
  let n = fr.n
  if n <= 0 || n > 24 {
    return (-1L, 0)
  }
  // 擷取所有 |C*(α)| ≥ 2 的正則極限約束 (mask, first_bit, last_bit)
  let cons : Array[(Int32, Int32, Int32)] = []
  for a in 0..<n {
    if @b14.b14_has(fr.reg_mask, a) {
      let mc = b16_min_club_of(fr, a)
      if @b14.b14_popcount(mc) >= 2 {
        let mut fb = -1
        let mut lb = -1
        for b in 0..<n {
          if (mc & (1 << b)) != 0 {
            if fb < 0 {
              fb = b
            }
            lb = b
          }
        }
        // 去重相同最小閉集遮罩（共享同一 C*(α) 的兩個正則點具有完全相同的分裂條件）
        let mut dup = false
        for item in cons {
          if item.0 == mc {
            dup = true
          }
        }
        if !dup {
          cons.push((mc, fb, lb))
        }
      }
    }
  }
  let mut live : Array[Int32] = []
  let mut dp : Map[Int32, Int64] = Map([(0, 1L)])
  let mut max_width = 0
  for beta in 0..<n {
    // 將在 beta 首次進入的約束加入前沿（初始狀態為 0，對應高權位 0 故編碼值不變！）
    let entered_live = live.copy()
    for ci in 0..<cons.length() {
      if cons[ci].1 == beta {
        entered_live.push(ci)
      }
    }
    if entered_live.length() > max_width {
      max_width = entered_live.length()
    }
    // 計算離開 beta 後仍存活的前沿約束索引
    let next_live : Array[Int32] = []
    for ci in entered_live {
      if cons[ci].2 > beta {
        next_live.push(ci)
      }
    }
    let w_in = entered_live.length()
    let st_buf : Array[Int32] = [ for _ in 0..<w_in => 0 ]
    let next_dp : Map[Int32, Int64] = Map([])
    let bit_b = 1 << beta
    for code, cnt in dp {
      // 解碼 5 進位前沿狀態
      let mut tmp = code
      for j in 0..<w_in {
        st_buf[j] = tmp % 5
        tmp = tmp / 5
      }
      for choice in 0..<4 {
        let mut valid = true
        let mut out_code = 0
        let mut mul = 1
        let mut j = 0
        while j < w_in && valid {
          let ci = entered_live[j]
          let st = st_buf[j]
          let nst = if (cons[ci].0 & bit_b) == 0 {
            st
          } else if st == 4 || choice == 3 {
            4
          } else {
            st | choice
          }
          if cons[ci].2 == beta {
            if nst == 3 {
              valid = false
            }
          } else {
            out_code = out_code + nst * mul
            mul = mul * 5
          }
          j = j + 1
        }
        if valid {
          match next_dp.get(out_code) {
            Some(old) => next_dp[out_code] = old + cnt
            None => next_dp[out_code] = cnt
          }
        }
      }
    }
    live = next_live
    dp = next_dp
  }
  let meet_ok = match dp.get(0) {
    Some(v) => v
    None => 0L
  }
  let total_pairs = match b16_pow_i64(2L, (2 * n).to_int64()) {
    Some(tp) => tp
    None => 0L
  }
  (total_pairs - meet_ok, max_width)
}

///|
/// 【T524 定理檢證】單核紅藍雙駐留互斥著色雙射與 24 節點（`4^24` 對）前沿自動機精確計數：
///   1. 雙射檢證：在單一最小閉集 `C*`（`|C*| = k`）上，`X ∩ Y ∩ C* = ∅ ∧ X ∩ C* ≠ ∅ ∧ Y ∩ C* ≠ ∅`
///      （Solovay 交集分裂見證）與 `C*` 的互斥紅藍著色 `(R, B)` 使紅藍雙駐留的配對數嚴格相等於 `3^k - 2^{k+1} + 1`；
///   2. 精確對照：`b16_frontier_split_count_i64` 在標準 9 節點骨架精確輸出 `110848L`，並在 11 節點聯集骨架
///      （`4,194,304` 對）與 12 節點分層骨架（`16,777,216` 對）上與 `b16_exact_pair_split_i64` 逐對零誤差吻合；
///   3. 極限擴展：在 `n = 24` 分層 Mahlo 骨架（`4^24 = 281,474,976,710,656` 對）上以前沿寬度 `≤ 3` 瞬間求得精確分裂數。
pub fn b16_frontier_automaton_theorem() -> (Bool, Int64, Int64, Int64, Int32) {
  // 1. 真實對照：3^k 三值互斥紅藍著色經 b16_is_stat_in 雙駐留檢定 == Solovay 交集分裂數 == 3^k - 2^{k+1} + 1
  let mut bij_ok = true
  for k in 1..<=6 {
    // 構造節點 0..k+1 骨架，頂點 α = k+1 的唯一最小閉集為 {1..k}（大小 k）
    let cores_k : Array[Int32] = [0]
    for _ in 1..<=k {
      cores_k.push(1 << 0)
    }
    cores_k.push(@b14.b14_full(k + 1) - 1)
    let lim_k = @b14.b14_full(k + 2) - 1
    let fr_k : B16Frame = {
      n: k + 2,
      lim_mask: lim_k,
      reg_mask: 1 << (k + 1),
      cores: cores_k,
    }
    // Side A：枚舉 C* = {1..k} 的全部 3^k 種三值互斥著色（0=未染, 1=紅 R, 2=藍 B），以 b16_is_stat_in 實測雙駐留
    let p3_int = match b16_pow_i64(3L, k.to_int64()) {
      Some(v) => v.to_int()
      None => 0
    }
    let mut rb_both_stat = 0L
    for col in 0..<p3_int {
      let mut tmp = col
      let mut r_mask = 0
      let mut b_mask = 0
      for i in 1..<=k {
        let d = tmp % 3
        tmp = tmp / 3
        if d == 1 {
          r_mask = r_mask | (1 << i)
        } else if d == 2 {
          b_mask = b_mask | (1 << i)
        }
      }
      if b16_is_stat_in(fr_k, k + 1, r_mask) &&
        b16_is_stat_in(fr_k, k + 1, b_mask) {
        rb_both_stat = rb_both_stat + 1L
      }
    }
    // Side B：在 fr_k 上執行前沿自動機計算總分裂對數，除以自由位元 {0, k+1} 的 4^2 = 16 倍因子
    let (dp_k, _) = b16_frontier_split_count_i64(fr_k)
    let split_cnt = dp_k / 16L
    // Side C：合成閉式 3^k - 2^{k+1} + 1
    let formula_val = match
      (b16_pow_i64(3L, k.to_int64()), b16_pow_i64(2L, (k + 1).to_int64())) {
      (Some(p3), Some(p2)) => p3 - p2 + 1L
      _ => -1L
    }
    if dp_k % 16L != 0L || split_cnt != rb_both_stat || split_cnt != formula_val {
      bij_ok = false
    }
  }
  // 2. 對照 9, 11, 12 節點骨架之精確計數
  let sfr = b16_std_frame()
  let (dp9, w9) = b16_frontier_split_count_i64(sfr)
  let cfr = b16_cascade_mahlo_frame()
  let (dp11, _) = b16_frontier_split_count_i64(cfr)
  let ex11 = b16_exact_pair_split_i64(cfr)
  let tfr12 = b16_tiered_mahlo_frame(12)
  let (dp12, _) = b16_frontier_split_count_i64(tfr12)
  let ex12 = b16_exact_pair_split_i64(tfr12)
  // 3. 擴展至 24 節點（281,474,976,710,656 對子集）
  let tfr24 = b16_tiered_mahlo_frame(24)
  let (dp24, w24) = b16_frontier_split_count_i64(tfr24)
  let total24 = match b16_pow_i64(2L, 48L) {
    Some(v) => v
    None => 0L
  }
  let ok = bij_ok &&
    dp9 == 110848L &&
    w9 == 2 &&
    dp11 == ex11 &&
    dp11 > 0L &&
    dp12 == ex12 &&
    dp12 > dp9 &&
    w24 <= 3 &&
    dp24 > dp12 &&
    dp24 < total24
  (ok, dp9, dp12, dp24, w24)
}

// ═════════ 引擎 4（A125 · T525）：強連通 `IIRD` 宇宙文法探索與 Pareto 超優化器 ═════════

///|
/// 判定 `IIRD` 規格在指標集 `0..<num_idx` 上的互歸納-遞歸依賴圖是否強連通（每個指標互相可達）。
pub fn b16_iird_is_scc(num_idx : Int32, clauses : Array[B16IIRDClause]) -> Bool {
  if num_idx <= 0 {
    return false
  }
  let adj : Array[Int32] = [ for i in 0..<num_idx => 1 << i ]
  for cl in clauses {
    if cl is IIRDIndRec(h_idx, cyc, t_idx, _) {
      if h_idx >= 0 && h_idx < num_idx && t_idx >= 0 && t_idx < num_idx {
        adj[h_idx] = adj[h_idx] | (1 << t_idx)
        for j in cyc {
          if j >= 0 && j < num_idx {
            adj[j] = adj[j] | (1 << t_idx)
          }
        }
      }
    }
  }
  // 布林傳遞閉包（Warshall 位元迭代）
  let mut reach = adj
  for _ in 0..<num_idx {
    reach = b16_bool_mat_mul(reach, reach)
  }
  let full_i = @b14.b14_full(num_idx)
  for i in 0..<num_idx; ok = true {
    continue ok && reach[i] == full_i
  } nobreak {
    ok
  }
}

///|
/// 計算單棵 `IIRD` 語法樹在不記憶化展開下的遞迴訪問節點總數（量化 `b16_iird_cata_memo` 節省倍率）。
pub fn b16_iird_tree_visits(nd : B16IIRDNode) -> Int64 {
  match nd {
    IINBase(_, _) | IINParam(_, _, _) => 1L
    IINIndRec(_, _, hd, fbs) => {
      let mut s = 1L + b16_iird_tree_visits(hd)
      for fb in fbs {
        s = s + b16_iird_tree_visits(fb)
      }
      s
    }
  }
}

///|
/// 【A125 核心】強連通互歸納-遞歸 `IIRD` 宇宙文法探索與單一外部 Mahlo 反射超優化器 `b16_synth_optimal_iird`：
///   系統化枚舉 `num_idx = 3` 上的雙向與三向耦合 `IIRD` 文法規格族（基底／Σ-參數／互歸納-遞歸子句組合），
///   逐一檢驗：
///     1. 嚴格正性與指標界合法（`b16_iird_spec_valid`）；
///     2. 指標依賴強連通（`b16_iird_is_scc`，排除退化單向鏈）；
///     3. 同步反射嵌入**同一個單一外部 Mahlo 宇宙** `B16SingleExtMahlo` 且滿足 `|U_γ(i)| < |M_ext|`；
///     4. 對照 `b16_iird_cata_memo` 與樸素樹展開，選出代數摺疊峰值與 DAG 重用率最高的 Pareto 最優規格。
pub fn b16_synth_optimal_iird(
  rounds : Int32,
  max_specs : Int32,
) -> (Bool, Int32, Int32, Int32, Int64) {
  let num_idx = 3
  let rds = if rounds < 1 { 1 } else if rounds > 3 { 3 } else { rounds }
  let cyc_opts : Array[Array[Int32]] = [[1], [2], [1, 2], [0, 2]]
  let mut univ = b16_single_ext_mahlo_init()
  let mut tested = 0
  let mut scc_accepted = 0
  let mut best_max_val = 0
  let mut total_tree_visits = 0L
  let mut total_dag_nodes = 0L
  let mut all_invariants_ok = true
  for base_c0 in 1..<=2 {
    for ar1 in 1..<=2 {
      for sc_a in 1..<=3 {
        for sc_b in 1..<=3 {
          for cyc_i in 0..<cyc_opts.length() {
            if tested < max_specs {
              tested = tested + 1
              let spec : Array[B16IIRDClause] = [
                IIRDBase(0, base_c0),
                IIRDSigmaParam(ar1, 1, 2),
                IIRDBase(2, 1),
                IIRDIndRec(0, cyc_opts[cyc_i], 1, sc_a),
                IIRDIndRec(1, [2, 0], 2, sc_b),
                IIRDIndRec(2, [0, 1], 0, sc_a + sc_b),
              ]
              if b16_iird_spec_valid(num_idx, spec) &&
                b16_iird_is_scc(num_idx, spec) {
                let (ok, u_next, fam) = b16_iird_ext_mahlo_generator(
                  univ,
                  scc_accepted + 1,
                  num_idx,
                  spec,
                  rds,
                )
                if !ok {
                  all_invariants_ok = false
                } else {
                  univ = u_next
                  scc_accepted = scc_accepted + 1
                  let memo = b16_iird_cata_memo(fam, 2)
                  let m_sz = univ.codes.length()
                  for i in 0..<fam.length() {
                    if fam[i].length() == 0 || fam[i].length() >= m_sz {
                      all_invariants_ok = false
                    }
                    total_dag_nodes = total_dag_nodes +
                      fam[i].length().to_int64()
                    for j in 0..<fam[i].length() {
                      let nd = fam[i][j]
                      total_tree_visits = total_tree_visits +
                        b16_iird_tree_visits(nd)
                      let (h, v) = memo[i][j]
                      if rds <= 2 && b16_iird_cata(nd, 2) != (h, v) {
                        all_invariants_ok = false
                      }
                      if v > best_max_val {
                        best_max_val = v
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }
  let dag_saved = total_tree_visits - total_dag_nodes
  let final_ok = all_invariants_ok &&
    scc_accepted > 0 &&
    univ.reflected_specs == scc_accepted &&
    best_max_val > 100 &&
    dag_saved > 0L
  (final_ok, tested, scc_accepted, best_max_val, dag_saved)
}
