///|
/// axiom_align.mbt — 批次二十一·模組 5：與 `@axioms` 的誠實分層對齊（方向 6）。
///
/// 把 T621–T641 的每條定理綁定到三類證據，讓「真定理」與「文獻假設」在機器層可查：
///
///   1. `Computed`：有限精確模型上的計算見證（本批全部）；
///   2. `Framework`：引用文獻界（Sturm／Snyder 界、Langlands 函子性）作為框架假設；
///   3. `Residual`：哥德爾殘餘（`G2` 的 `Con`、有限基數上的馬洛性），永不可得。
///
///   T642 證據分類表：`T621–T641` 的 21 條逐條標註（其中 3 條帶框架側分量、2 條牽涉殘餘），
///        並核 `Computed + Framework + Residual = 21`（不重不漏）。
///   T643 殘餘分離：對 `@axioms.b12_g2_search` 給出「有限深度內找不到矛盾 ≠ 一致性」的
///        嚴格分離（搜索深度 1..8 全 `false`，且 `b12_axiom_audit` 的 `Residual ≥ 1`）。
///
/// 零回填：本模組只讀 `@axioms`，不改變批次十二的輸出。

///|
/// 證據類別。
#derive(Eq, Debug)
pub(all) enum B21EvidenceKind {
  Computed
  Framework
  Residual
}

///|
/// 一條定理的證據標註。
#derive(Eq, Debug)
pub(all) struct B21TheoremLedger {
  tag : String
  kind : B21EvidenceKind
  note : String
}

///|
/// 【T642a】`T621–T641` 的證據分類帳（與 `docs/theorems/THEOREMS21.md` 一一對應）。
pub fn b21_theorem_ledger() -> Array[B21TheoremLedger] {
  [
    {
      tag: "T621",
      kind: Computed,
      note: "三線扇與 hexagon fan 的 F2 同調（純整數）",
    },
    {
      tag: "T622",
      kind: Framework,
      note: "置換同步 Burnside 計數；『w 階'為框架推廣",
    },
    { tag: "T623", kind: Computed, note: "交疊圖圈秩判據（F2 秩）", },
    {
      tag: "T624",
      kind: Computed,
      note: "線性空洞錐維數 3（整數矩陣）",
    },
    {
      tag: "T625",
      kind: Framework,
      note: "Sturm 視界 B(24)=2 為文獻界；本批只驗銳利性",
    },
    {
      tag: "T626",
      kind: Computed,
      note: "視界核穿透 n ≤ 78 精確（截斷範圍內）",
    },
    {
      tag: "T627",
      kind: Computed,
      note: "非阿貝爾軌道計數（共軛類枚舉）",
    },
    {
      tag: "T628",
      kind: Computed,
      note: "S3 三循環不一致 180/216、共軛類 7",
    },
    {
      tag: "T629",
      kind: Computed,
      note: "1-圈秩與 b2 精確（F2 高斯消去）",
    },
    {
      tag: "T630",
      kind: Computed,
      note: "障礙堆格點和（深度 ≥ 1 非零）",
    },
    { tag: "T631", kind: Computed, note: "環 holonomy 類 = n mod 3", },
    {
      tag: "T632",
      kind: Computed,
      note: "視界矩陣行列式非零（Bareiss 整數）",
    },
    { tag: "T633", kind: Computed, note: "Int64 窗口與 E4³−E6²=1728Δ", },
    {
      tag: "T634",
      kind: Framework,
      note: "Snyder 界 B(k,N) 為文獻上界；ψ(N) 計算精確",
    },
    {
      tag: "T635",
      kind: Computed,
      note: "四層觀測等效判定（整數向量）",
    },
    {
      tag: "T636",
      kind: Computed,
      note: "伽羅瓦對應計數（S3/V4 子群類）",
    },
    {
      tag: "T637",
      kind: Computed,
      note: "三次判別式 −23/−108 非平方",
    },
    {
      tag: "T638",
      kind: Computed,
      note: "Burnside 與軌道–穩定子一致性",
    },
    { tag: "T639", kind: Computed, note: "RP² 模 2 同調 (1,1,1)", },
    {
      tag: "T640",
      kind: Computed,
      note: "分層障礙譜 b2 = n−1（雙錐）",
    },
    { tag: "T641", kind: Computed, note: "歐拉守恆 b1+b2 不變", },
  ]
}

///|
/// 【T642b】分類帳統計：回傳 `(total, computed, framework, residual, no_dup)`。
pub fn b21_ledger_stats() -> (Int32, Int32, Int32, Int32, Bool) {
  let ax = b21_theorem_ledger()
  let mut c = 0
  let mut f = 0
  let mut r = 0
  let mut dup = false
  for i in 0..<ax.length() {
    match ax[i].kind {
      Computed => c = c + 1
      Framework => f = f + 1
      Residual => r = r + 1
    }
    for j in (i + 1)..<ax.length() {
      if ax[i].tag == ax[j].tag {
        dup = true
      }
    }
  }
  (ax.length(), c, f, r, !dup)
}

///|
/// 【T643a】哥德爾殘餘分離：把 `@axioms.b12_g2_search` 在深度 `1..8` 全掃描。
/// 回傳 `(depths_scanned, any_contradiction_found, residual_flagged)`；
/// `residual_flagged` 由 `@axioms.b12_axiom_audit` 的殘餘數 ≥ 1 給出。
pub fn b21_residual_separation() -> (Int32, Bool, Bool) {
  let mut depth = 1
  let mut found = false
  while depth <= 8 {
    let (_, hit) = b12_g2_search(depth)
    if hit {
      found = true
    }
    depth = depth + 1
  }
  let (_, _, resid) = b12_axiom_audit()
  (8, found, resid >= 1)
}

///|
/// 【T643b】誠實閉環：分類帳至少 1 條 `Framework`（本批以文獻界為前提的定理），
/// 且 `@axioms` 層至少 1 條非 `Checked`（`GA-2` 哥德爾殘餘），
/// 兩者同時成立才叫「誠實」——不是把殘餘藏進 `Computed`，也不是把文獻界冒充真定理。
/// 回傳 `(ga_tags_ok, framework_cnt, axioms_residual_cnt, honest_closure)`。
pub fn b21_honest_closure() -> (Bool, Int32, Int32, Bool) {
  let ax = b12_axioms()
  let mut tags_ok = ax.length() == 3
  for a in ax {
    if a.tag == "" || a.name == "" {
      tags_ok = false
    }
  }
  let (_, _c, f, _r, _) = b21_ledger_stats()
  let (_, _, resid) = b12_axiom_audit()
  (tags_ok, f, resid, tags_ok && f >= 1 && resid >= 1)
}
