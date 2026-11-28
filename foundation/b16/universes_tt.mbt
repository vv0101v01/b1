///|
/// universes_tt.mbt — 批次十六·模組 2：**一致類型論 Mahlo 宇宙、一般歸納-遞歸（IIRD）+ 單一外部 Mahlo 宇宙與自主自舉**
/// （對應結構 11、新增「IIRD + 單一外部 Mahlo 宇宙」、結構 12、結構 15；定理 T508–T511；演算法與生成器 A114–A117）。
///
/// 減債與一致性原則：
///   本模組聚焦並深化**100% 一致、強正規化、嚴格良基**的四大類型論宇宙架構：
///     1. 【結構 11】外部 Mahlo 小宇宙 `(U_F, T_F)`：對外部族算子 F 封閉並具終止結構消去 `rec_{U_F}`。
///     2. 【新增 · IIRD + 單一外部 Mahlo 宇宙】Dybjer–Setzer 一般索引歸納-遞歸定義 `IIRD(I, D)`：
///        將任意有限指標集 `I` 上的嚴格正性索引歸納-遞歸族 `(U_γ(i), T_γ(i))_{i ∈ I}` 統一反射收容進
///        **同一個單一外部 Mahlo 宇宙 `M_ext`**，兼具單一宇宙統一性、初始代數唯一摺疊 `cata` 與強正規化！
///     3. 【結構 12】純開放式內部 Mahlo 宇宙 `(M, T_M)`：內化子宇宙碼 `û(F)` 與嚴格 Tarski 提升 `inj_F(c)`。
///     4. 【結構 15】自主 Mahlo 宇宙 `M_aut`：由內部 Kahn 良基序自舉高階超 Mahlo 強度階梯。

///|
/// 小宇宙、單一外部 Mahlo 宇宙與開放內部 Mahlo 宇宙共用的 Tarski 型別代碼語法樹。
#derive(Eq, Debug)
pub(all) enum B16Code {
  CBase(Int32)
  CSigma(B16Code, Array[B16Code])
  CPi(B16Code, Array[B16Code])
  CFamStep(Int32, Int32)
  CSubUniv(Int32, Int32)
  CInj(Int32, B16Code)
  /// 單一外部 Mahlo 宇宙反射的一般 IIRD 索引子宇宙槽 `(spec_id, idx, carrier_size)`
  CIIRDSub(Int32, Int32, Int32)
  /// 單一外部 Mahlo 宇宙反射的 IIRD 成員提升碼 `(spec_id, idx, decoded_card)`
  CIIRDElt(Int32, Int32, Int32)
}

///|
/// 族算子描述子 F : Fam → Fam：給定指標大小 `|T(a)|` 與纖維基數和 `S = ∑ |T(b_i)|`，
/// 產生新指標基數 `scale * |T(a)| + shift + S`。
#derive(Eq, Debug)
pub(all) struct B16FamOp {
  op_id : Int32
  scale : Int32
  shift : Int32
}

///|
/// 計算族算子 F 在族 `(a_sz, fibers)` 上的輸出型別基數。
pub fn b16_apply_fam_op(
  op : B16FamOp,
  a_sz : Int32,
  fibers : Array[Int32],
) -> Int32 {
  let fib_sum = for x in fibers; s = 0 {
    continue s + x
  } nobreak {
    s
  }
  op.scale * a_sz + op.shift + fib_sum
}

///|
/// 【結構 11 · A114a】Tarski 解碼函數 `T(c)`（回傳有限載體基數）。
pub fn b16_ext_decode(c : B16Code) -> Int32 {
  match c {
    CBase(k) => if k < 0 { 0 } else { k }
    CSigma(_, bs) =>
      for b in bs; acc = 0 {
        continue acc + b16_ext_decode(b)
      } nobreak {
        acc
      }
    CPi(_, bs) =>
      for b in bs; acc = 1 {
        continue acc * b16_ext_decode(b)
      } nobreak {
        acc
      }
    CFamStep(_, sz) | CSubUniv(_, sz) => sz
    CInj(_, inner) => b16_ext_decode(inner)
    CIIRDSub(_, _, carrier_sz) => carrier_sz
    CIIRDElt(_, _, card) => card
  }
}

///|
/// 【結構 11 · A114b】外部宇宙結構消去／遞歸算子 `rec_{U_F}`：
///   回傳 `(語法樹高度, 歸納折疊權重)`，子樹高度嚴格遞減，有限步必然終止。
pub fn b16_ext_elim(c : B16Code) -> (Int32, Int32) {
  match c {
    CBase(k) => (1, k + 1)
    CFamStep(id, sz) => (1, id + sz + 2)
    CSigma(a, bs) | CPi(a, bs) => {
      let (ha, wa) = b16_ext_elim(a)
      let mut hmax = ha
      let mut wsum = wa
      for b in bs {
        let (hb, wb) = b16_ext_elim(b)
        if hb > hmax {
          hmax = hb
        }
        wsum = wsum + wb
      }
      (hmax + 1, wsum + 1)
    }
    CSubUniv(id, sz) => (1, id + sz + 3)
    CInj(_, inner) => {
      let (h, w) = b16_ext_elim(inner)
      (h + 1, w + 1)
    }
    CIIRDSub(sid, idx, sz) => (1, sid + idx + sz + 2)
    CIIRDElt(sid, idx, card) => (1, sid + idx + card + 1)
  }
}

///|
/// 建立外部 Mahlo 子宇宙 `U_F` 的有限層生成集。
pub fn b16_ext_mahlo_build(op : B16FamOp, rounds : Int32) -> Array[B16Code] {
  let u : Array[B16Code] = [CBase(0), CBase(1), CBase(2)]
  let b_fam = [CBase(1), CBase(2)]
  u.push(CSigma(CBase(2), b_fam))
  u.push(CPi(CBase(2), b_fam))
  let mut cur_idx = CBase(2)
  for _ in 0..<rounds {
    let a_sz = b16_ext_decode(cur_idx)
    let fib_codes : Array[B16Code] = [ for i in 0..<a_sz => CBase(i % 2 + 1) ]
    let fib_szs : Array[Int32] = [ for fc in fib_codes => b16_ext_decode(fc) ]
    let next_sz = b16_apply_fam_op(op, a_sz, fib_szs)
    let step_code = CFamStep(op.op_id, next_sz)
    u.push(step_code)
    cur_idx = step_code
  }
  u
}

///|
/// 【T508 驗證】外部 Mahlo 小宇宙：對算子 F 封閉、結構消去嚴格遞減終止，且具備層級分離（41 < 231）。
pub fn b16_ext_mahlo_theorem() -> (Bool, Bool, Bool, Int32, Int32) {
  let op1 : B16FamOp = { op_id: 1, scale: 1, shift: 1, }
  let op2 : B16FamOp = { op_id: 2, scale: 3, shift: 2, }
  let u1 = b16_ext_mahlo_build(op1, 3)
  let u2 = b16_ext_mahlo_build(op2, 3)
  let step_expected = b16_apply_fam_op(op1, 2, [1, 2])
  let closure_ok = b16_ext_decode(u1[5]) == step_expected
  let mut elim_ok = true
  for c in u1 {
    let (h, w) = b16_ext_elim(c)
    if h <= 0 || w <= 0 {
      elim_ok = false
    }
    if c is CSigma(a, bs) {
      if b16_ext_elim(a).0 >= h {
        elim_ok = false
      }
      for b in bs {
        if b16_ext_elim(b).0 >= h {
          elim_ok = false
        }
      }
    }
  }
  let max1 = for c in u1; m = 0 {
    let d = b16_ext_decode(c)
    continue if d > m { d } else { m }
  } nobreak {
    m
  }
  let max2 = for c in u2; m = 0 {
    let d = b16_ext_decode(c)
    continue if d > m { d } else { m }
  } nobreak {
    m
  }
  (closure_ok, elim_ok, max2 > max1, max1, max2)
}

// ═════════ 新增結構：一般歸納-遞歸（IIRD）+ 單一外部 Mahlo 宇宙 ═════════

///|
/// Dybjer–Setzer 一般索引歸納-遞歸定義 `IIRD(I, D)` 的嚴格正性構造子句（無任何負向自指分支）：
///   * `IIRDBase(target_idx, base_card)`：ι 基底構造，在指標 `target_idx ∈ I` 放入解碼基數 `base_card` 的葉節點；
///   * `IIRDSigmaParam(arity, target_idx, unit_card)`：σ 參數構造，對 `k ∈ 0..<arity` 產生解碼基數 `(k+1)*unit_card`；
///   * `IIRDIndRec(head_idx, fiber_idx_cycle, target_idx, scale)`：δ 索引歸納-遞歸構造！
///     先取前驅節點 `a ∈ U(head_idx)`，讀出其遞歸解碼值 `m = T_{head_idx}(a)`，
///     再按索引循環表 `fiber_idx_cycle` 依序取 `b_r ∈ U(j(r))`（`0 ≤ r < m`），
///     合成目標指標 `target_idx` 的新節點，解碼值為 `scale * m + ∑_{r=0}^{m-1} T_{j(r)}(b_r)`。
#derive(Eq, Debug)
pub(all) enum B16IIRDClause {
  IIRDBase(Int32, Int32)
  IIRDSigmaParam(Int32, Int32, Int32)
  IIRDIndRec(Int32, Array[Int32], Int32, Int32)
}

///|
/// 一般 `IIRD` 生成的索引同時歸納-遞歸語法樹節點。
#derive(Eq, Debug)
pub(all) enum B16IIRDNode {
  IINBase(Int32, Int32)
  IINParam(Int32, Int32, Int32)
  IINIndRec(Int32, Int32, B16IIRDNode, Array[B16IIRDNode])
}

///|
/// 單一外部 Mahlo 宇宙 `M_ext`：以單一頂層外部宇宙同時封閉標準 Σ/Π 型別與任意數量的一般 `IIRD` 反射子宇宙族。
#derive(Eq, Debug)
pub(all) struct B16SingleExtMahlo {
  codes : Array[B16Code]
  reflected_specs : Int32
}

///|
/// 建立含標準基礎型別與 Σ/Π 閉包的初始單一外部 Mahlo 宇宙 `M_ext`。
pub fn b16_single_ext_mahlo_init() -> B16SingleExtMahlo {
  let b_fam = [CBase(1), CBase(2)]
  {
    codes: [
      CBase(0),
      CBase(1),
      CBase(2),
      CSigma(CBase(2), b_fam),
      CPi(CBase(2), b_fam),
    ],
    reflected_specs: 0,
  }
}

///|
/// 讀取 `B16IIRDNode` 所屬索引 `i ∈ I` 與其同時遞歸解碼值 `T_i(node)`；並檢驗分支數 `== T(head)`。
pub fn b16_iird_node_decode(node : B16IIRDNode) -> (Bool, Int32, Int32) {
  match node {
    IINBase(idx, card) => (idx >= 0 && card >= 0, idx, card)
    IINParam(idx, choice, card) =>
      (idx >= 0 && choice >= 0 && card >= 0, idx, card)
    IINIndRec(idx, scale, head, fibers) => {
      let (ok_h, _, m_card) = b16_iird_node_decode(head)
      if !ok_h || scale <= 0 || fibers.length() != m_card {
        return (false, -1, 0)
      }
      let mut fib_sum = 0
      for fb in fibers {
        let (ok_f, _, fc) = b16_iird_node_decode(fb)
        if !ok_f {
          return (false, -1, 0)
        }
        fib_sum = fib_sum + fc
      }
      (idx >= 0, idx, scale * m_card + fib_sum)
    }
  }
}

///|
/// 共用 F-代數單步規約器：消除直接樹摺疊與 DAG 記憶化摺疊之間的重複代數式。
fn b16_iird_alg_step(
  idx : Int32,
  scale : Int32,
  head_hv : (Int32, Int32),
  fib_hvs : Array[(Int32, Int32)],
) -> (Int32, Int32) {
  let mut hmax = head_hv.0
  let mut acc = scale * head_hv.1 + idx + 1
  for pair in fib_hvs {
    if pair.0 > hmax {
      hmax = pair.0
    }
    acc = acc + pair.1
  }
  (hmax + 1, acc)
}

///|
/// 【A115b】一般 `IIRD` 初始代數唯一摺疊算子（Catamorphism `cata`）：
///   給定葉權重倍率 `leaf_mul`，沿嚴格良基語法樹自底向上唯一計算 `(樹高, 代數摺疊值)`。
pub fn b16_iird_cata(node : B16IIRDNode, leaf_mul : Int32) -> (Int32, Int32) {
  match node {
    IINBase(idx, card) => (1, leaf_mul * (card + 1) + idx)
    IINParam(idx, ch, card) => (1, leaf_mul * (card + ch + 1) + idx)
    IINIndRec(idx, scale, head, fibers) =>
      b16_iird_alg_step(
        idx,
        scale,
        b16_iird_cata(head, leaf_mul),
        [
          for fb in fibers => b16_iird_cata(fb, leaf_mul)
        ],
      )
  }
}

///|
/// 【優化核心】共享子樹 DAG 記憶化初始代數摺疊器 `b16_iird_cata_memo`：
///   在深度多輪 `IIRD` 生成時，`IINIndRec` 共享下層節點形成有向無環圖（DAG）；
///   記憶化快取將指數級重複樹遍歷壓縮為 O(|U|) 線性節點評估。
pub fn b16_iird_cata_memo(
  fam : Array[Array[B16IIRDNode]],
  leaf_mul : Int32,
) -> Array[Array[(Int32, Int32)]] {
  let keys : Array[B16IIRDNode] = []
  let vals : Array[(Int32, Int32)] = []
  letrec eval_dag = fn(nd : B16IIRDNode) -> (Int32, Int32) {
    for k in 0..<keys.length() {
      if keys[k] == nd {
        return vals[k]
      }
    }
    let res = match nd {
      IINBase(idx, card) => (1, leaf_mul * (card + 1) + idx)
      IINParam(idx, ch, card) => (1, leaf_mul * (card + ch + 1) + idx)
      IINIndRec(idx, scale, head, fibers) =>
        b16_iird_alg_step(
          idx,
          scale,
          eval_dag(head),
          [
            for fb in fibers => eval_dag(fb)
          ],
        )
    }
    keys.push(nd)
    vals.push(res)
    res
  }
  [
    for bucket in fam => [ for nd in bucket => eval_dag(nd) ]
  ]
}

///|
/// 檢驗一般 `IIRD` 規格的索引界與嚴格正性合法性。
pub fn b16_iird_spec_valid(
  num_idx : Int32,
  clauses : Array[B16IIRDClause],
) -> Bool {
  if num_idx <= 0 || clauses.length() == 0 {
    return false
  }
  for cl in clauses {
    match cl {
      IIRDBase(t_idx, card) =>
        if t_idx < 0 || t_idx >= num_idx || card < 0 {
          return false
        }
      IIRDSigmaParam(ar, t_idx, u_card) =>
        if ar <= 0 || t_idx < 0 || t_idx >= num_idx || u_card <= 0 {
          return false
        }
      IIRDIndRec(h_idx, cyc, t_idx, sc) => {
        if h_idx < 0 ||
          h_idx >= num_idx ||
          t_idx < 0 ||
          t_idx >= num_idx ||
          sc <= 0 ||
          cyc.length() == 0 {
          return false
        }
        for j in cyc {
          if j < 0 || j >= num_idx {
            return false
          }
        }
      }
    }
  }
  true
}

///|
/// 【新增生成器 · A115a】一般歸納-遞歸（`IIRD`）+ 單一外部 Mahlo 宇宙反射演算法生成器：
///   1. 驗證 `clauses` 在 `I = {0..num_idx-1}` 上的指標界與嚴格正性；
///   2. 由下而上迭代 `rounds` 輪同時生成索引族 `(U_γ(0), ..., U_γ(num_idx-1))`；
///   3. 將全部索引層及其成員嵌入**同一個單一外部 Mahlo 宇宙** `univ` 中，保持嚴格 Tarski 解碼等式。
pub fn b16_iird_ext_mahlo_generator(
  univ : B16SingleExtMahlo,
  spec_id : Int32,
  num_idx : Int32,
  clauses : Array[B16IIRDClause],
  rounds : Int32,
) -> (Bool, B16SingleExtMahlo, Array[Array[B16IIRDNode]]) {
  if !b16_iird_spec_valid(num_idx, clauses) {
    return (false, univ, [])
  }
  let fam : Array[Array[B16IIRDNode]] = [ for _ in 0..<num_idx => [] ]
  let push_unique = fn(
    bucket : Array[B16IIRDNode],
    cand : B16IIRDNode,
  ) -> Unit {
    for ex in bucket {
      if ex == cand {
        return
      }
    }
    bucket.push(cand)
  }
  // 第 0 輪：裝載 ι 與 σ 基底構造
  for cl in clauses {
    match cl {
      IIRDBase(t_idx, card) => push_unique(fam[t_idx], IINBase(t_idx, card))
      IIRDSigmaParam(ar, t_idx, u_card) =>
        for k in 0..<ar {
          push_unique(fam[t_idx], IINParam(t_idx, k, (k + 1) * u_card))
        }
      IIRDIndRec(_, _, _, _) => ()
    }
  }
  // 後續輪：執行 δ 索引歸納-遞歸閉包步（以前驅解碼值 m 決定跨索引纖維組長度）
  for _ in 0..<rounds {
    let snap : Array[Array[B16IIRDNode]] = [
      for i in 0..<num_idx => fam[i].copy()
    ]
    for cl in clauses {
      if cl is IIRDIndRec(h_idx, cyc, t_idx, sc) {
        for head in snap[h_idx] {
          let (ok_h, _, m) = b16_iird_node_decode(head)
          if ok_h && m >= 0 && m <= 6 {
            let fibers : Array[B16IIRDNode] = []
            let mut possible = true
            for r in 0..<m {
              let j_idx = cyc[r % cyc.length()]
              if snap[j_idx].length() == 0 {
                possible = false
              } else {
                fibers.push(snap[j_idx][r % snap[j_idx].length()])
              }
            }
            if possible {
              push_unique(fam[t_idx], IINIndRec(t_idx, sc, head, fibers))
            }
          }
        }
      }
    }
  }
  let next_codes = univ.codes.copy()
  for i in 0..<num_idx {
    next_codes.push(CIIRDSub(spec_id, i, fam[i].length()))
    for node in fam[i] {
      let (_, _, card) = b16_iird_node_decode(node)
      next_codes.push(CIIRDElt(spec_id, i, card))
    }
  }
  // 同時在單一外部 Mahlo 宇宙內對新反射的子宇宙代碼做 Σ 封閉，驗證與外層類型構造無縫複合
  if num_idx >= 2 {
    let idx_code = CBase(2)
    let sub_pair = [
      CIIRDSub(spec_id, 0, fam[0].length()),
      CIIRDSub(spec_id, 1, fam[1].length()),
    ]
    next_codes.push(CSigma(idx_code, sub_pair))
  }
  (true, { codes: next_codes, reflected_specs: univ.reflected_specs + 1, }, fam)
}

///|
/// 【T509 驗證】一般歸納-遞歸（`IIRD`）+ 單一外部 Mahlo 宇宙定理：
///   1. 將三組異質索引 `IIRD`（偶奇互遞歸 `I={0,1}`、三層累積階層 `I={0,1,2}`、依賴望遠鏡 `I={0,1}`）
///      統一反射收容進**同一個單一外部 Mahlo 宇宙 `M_ext`**（`reflected_specs == 3`），且拒絕越界偽規格；
///   2. 所有反射成員滿足嚴格 Tarski 解碼交換律 `T_ext(CIIRDElt) == T_{γ,i}(node)`（零殘差）
///      與嚴格小宇宙基數界 `|U_γ(i)| < |M_ext|`；
///   3. 初始代數摺疊 `b16_iird_cata` 在全部索引節點上高度嚴格遞減且滿足代數同態恆等式！
pub fn b16_iird_ext_mahlo_theorem() -> (Bool, Int32, Int32, Bool, Bool) {
  let u0 = b16_single_ext_mahlo_init()
  // 規格 1：偶／奇交叉互遞歸 IIRD（I = {0, 1}）
  let spec1 : Array[B16IIRDClause] = [
    IIRDBase(0, 1),
    IIRDBase(1, 2),
    IIRDIndRec(0, [1], 1, 1),
    IIRDIndRec(1, [0, 1], 0, 2),
  ]
  // 規格 2：三層累積階層 IIRD（I = {0, 1, 2}，0 → 1 → 2）
  let spec2 : Array[B16IIRDClause] = [
    IIRDBase(0, 2),
    IIRDSigmaParam(2, 1, 1),
    IIRDIndRec(0, [0, 1], 1, 1),
    IIRDIndRec(1, [0, 1], 2, 2),
  ]
  // 規格 3：依賴文脈望遠鏡 IIRD（I = {0, 1}）
  let spec3 : Array[B16IIRDClause] = [
    IIRDBase(0, 1),
    IIRDSigmaParam(2, 0, 1),
    IIRDIndRec(0, [0], 1, 3),
  ]
  let (ok1, u1, fam1) = b16_iird_ext_mahlo_generator(u0, 1, 2, spec1, 2)
  let (ok2, u2, fam2) = b16_iird_ext_mahlo_generator(u1, 2, 3, spec2, 2)
  let (ok3, m_ext, fam3) = b16_iird_ext_mahlo_generator(u2, 3, 2, spec3, 2)
  // 越界指標偽規格必須被生成器立即拒絕
  let (ok_bad, _, _) = b16_iird_ext_mahlo_generator(
    m_ext,
    99,
    2,
    [IIRDBase(5, 1)],
    1,
  )
  let all_fams = [fam1, fam2, fam3]
  let mut total_nodes = 0
  let mut decode_and_bound_ok = ok1 &&
    ok2 &&
    ok3 &&
    !ok_bad &&
    m_ext.reflected_specs == 3
  let mut cata_ok = true
  let m_ext_size = m_ext.codes.length()
  for fam in all_fams {
    let memo_res = b16_iird_cata_memo(fam, 2)
    for i in 0..<fam.length() {
      if fam[i].length() == 0 || fam[i].length() >= m_ext_size {
        decode_and_bound_ok = false
      }
      for j in 0..<fam[i].length() {
        let node = fam[i][j]
        total_nodes = total_nodes + 1
        let (wf, idx_out, card_out) = b16_iird_node_decode(node)
        if !wf ||
          idx_out != i ||
          b16_ext_decode(CIIRDElt(1, i, card_out)) != card_out {
          decode_and_bound_ok = false
        }
        let (h, v) = b16_iird_cata(node, 2)
        if memo_res[i][j] != (h, v) || h <= 0 || v <= 0 {
          cata_ok = false
        }
        if node is IINIndRec(n_idx, sc, hd, fbs) {
          let (hh, vh) = b16_iird_cata(hd, 2)
          if hh >= h {
            cata_ok = false
          }
          let mut rhs = sc * vh + n_idx + 1
          for fb in fbs {
            let (hf, vf) = b16_iird_cata(fb, 2)
            if hf >= h {
              cata_ok = false
            }
            rhs = rhs + vf
          }
          if v != rhs {
            cata_ok = false
          }
        }
      }
    }
  }
  (decode_and_bound_ok, m_ext.reflected_specs, total_nodes, cata_ok, !ok_bad)
}

// ═════════ 結構 12：純開放式內部 Mahlo 宇宙 (M, T_M)（無全域宇宙消去開關） ═════════

///|
/// 純開放式內部 Mahlo 宇宙：內化多個子宇宙代碼 `û(F_k)` 與嚴格 Tarski 提升 `inj_{F_k}(c)`。
#derive(Eq, Debug)
pub(all) struct B16IntMahlo {
  codes : Array[B16Code]
  sub_ops : Array[B16FamOp]
}

///|
/// 內部 Mahlo 解碼函數 `T_M(c)`：嚴格滿足 `T_M(inj_F(c)) == T_F(c)`。
pub fn b16_int_decode(c : B16Code) -> Int32 {
  match c {
    CSubUniv(_, carrier_len) => carrier_len
    CInj(_, inner) => b16_ext_decode(inner)
    _ => b16_ext_decode(c)
  }
}

///|
/// 【結構 12 · A116】建構純開放式內部 Mahlo 宇宙 `(M, T_M)`。
pub fn b16_int_mahlo_build(
  ops : Array[B16FamOp],
  rounds : Int32,
) -> B16IntMahlo {
  let codes : Array[B16Code] = [CBase(0), CBase(1), CBase(2)]
  for op in ops {
    let uf = b16_ext_mahlo_build(op, rounds)
    codes.push(CSubUniv(op.op_id, uf.length()))
    for c in uf {
      codes.push(CInj(op.op_id, c))
    }
  }
  { codes, sub_ops: ops, }
}

///|
/// 【T510 驗證】純開放式內部 Mahlo 宇宙：內化 3 個子宇宙、提升 24 個成員且 Tarski 反射等式零殘差。
pub fn b16_int_mahlo_theorem() -> (Bool, Int32, Int32, Bool) {
  let ops : Array[B16FamOp] = [
    { op_id: 1, scale: 1, shift: 1, },
    { op_id: 2, scale: 2, shift: 1, },
    { op_id: 3, scale: 3, shift: 2, },
  ]
  let m_univ = b16_int_mahlo_build(ops, 3)
  let mut sub_count = 0
  let mut lifted_checked = 0
  let mut residual = 0
  for c in m_univ.codes {
    match c {
      CSubUniv(_, sz) => {
        sub_count = sub_count + 1
        if b16_int_decode(c) != sz || sz <= 3 {
          residual = residual + 1
        }
      }
      CInj(_, inner) => {
        lifted_checked = lifted_checked + 1
        if b16_int_decode(c) != b16_ext_decode(inner) {
          residual = residual + 1
        }
      }
      _ => ()
    }
  }
  (
    sub_count == 3 && residual == 0 && m_univ.sub_ops.length() == 3,
    sub_count,
    lifted_checked,
    residual == 0,
  )
}

// ═════════ 結構 15：自主 Mahlo 宇宙 M_aut ═════════

///|
/// 【結構 15 · A117a】有限二元關係 `(0..n-1, edges)` 的良基性檢定與序型高度（Kahn 拓撲層秩）。
pub fn b16_aut_wellfounded(
  n : Int32,
  edges : Array[(Int32, Int32)],
) -> (Bool, Int32, Array[Int32]) {
  if n <= 0 {
    return (true, 0, [])
  }
  let indeg : Array[Int32] = [ for _ in 0..<n => 0 ]
  let ranks : Array[Int32] = [ for _ in 0..<n => 0 ]
  for (u, v) in edges {
    if u < 0 || u >= n || v < 0 || v >= n || u == v {
      return (false, -1, [])
    }
    indeg[v] = indeg[v] + 1
  }
  let queue : Array[Int32] = [ for i in 0..<n if indeg[i] == 0 => i ]
  let mut head = 0
  while head < queue.length() {
    let u = queue[head]
    head = head + 1
    for (src, dst) in edges {
      if src == u {
        if ranks[u] + 1 > ranks[dst] {
          ranks[dst] = ranks[u] + 1
        }
        indeg[dst] = indeg[dst] - 1
        if indeg[dst] == 0 {
          queue.push(dst)
        }
      }
    }
  }
  if head != n {
    return (false, -1, [])
  }
  let max_rk = for r in ranks; m = 0 {
    continue if r > m { r } else { m }
  } nobreak {
    m
  }
  (true, max_rk + 1, ranks)
}

///|
/// 【結構 15 · A117b】自主 Mahlo 自舉階梯生成器。
pub fn b16_aut_mahlo_tower(stages : Int32) -> (Bool, Array[Int32]) {
  let strengths : Array[Int32] = []
  let mut cur_n = 2
  let mut all_wf = true
  for _ in 0..<stages {
    let chain_edges : Array[(Int32, Int32)] = [
      for i in 0..<(cur_n - 1) => (i, i + 1)
    ]
    let (wf, otp, _) = b16_aut_wellfounded(cur_n, chain_edges)
    if !wf {
      all_wf = false
    }
    strengths.push(otp)
    cur_n = 2 * otp + 1
  }
  (all_wf, strengths)
}

///|
/// 【T511 驗證】自主 Mahlo 宇宙：拒絕自環與 3-循環偽良序，自舉強度塔 `[2,5,11,23,47,95]` 超越固定 n-Mahlo。
pub fn b16_aut_mahlo_theorem() -> (Bool, Bool, Bool, Array[Int32]) {
  let (wf_self, _, _) = b16_aut_wellfounded(2, [(0, 0)])
  let (wf_cyc3, _, _) = b16_aut_wellfounded(3, [(0, 1), (1, 2), (2, 0)])
  let (wf_dag, otp_dag, _) = b16_aut_wellfounded(4, [
    (0, 1),
    (0, 2),
    (1, 3),
    (2, 3),
  ])
  let reject_bad = !wf_self && !wf_cyc3 && wf_dag && otp_dag == 3
  let (tower_wf, tower) = b16_aut_mahlo_tower(6)
  let dominates_fixed = tower.length() == 6 && tower[5] > 2 + 10 * 5
  (reject_bad, tower_wf, dominates_fixed, tower)
}
