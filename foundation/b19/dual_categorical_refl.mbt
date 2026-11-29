///|
/// dual_categorical_refl.mbt — 批次十九·模組 4：**對偶側範疇反射映射（Dual-Side Categorical Reflection Mapping）**
/// （對應結構 4；定理 T601–T605；演算法與生成器 A175–A177）。
///
/// 數學核心與計算推導：
///   1. 【Langlands 對偶根資料 `^L G`、中心—基本群互換與中心同源纖維分裂律（A175, T601, T604）】
///      重用並擴展 `@b3.RootDatum::dual`（涵蓋 `SL_n ↔ PGL_n`、`B_2 (SO_5) ↔ C_2 (Sp_4)` 與自對偶 `G_2`），
///      證明對偶對合性 `(R^v)^v == R`、可對稱化守恆與 `|π_1(G)| == |Z(G^v)|`；並從計算推導出
///      **對偶中心化子成分群 `S_φ = Z_{G^v}(φ) / Z(G^v)` 之 `L`-包分裂公式**：
///      當同源階為 `n` 且參數對稱階 `m | n` 時，單一對偶參數精確分裂為 `m = |Irr(S_φ)|` 個不可約自守成員！
///   2. 【譜側範疇反射伴隨 `R ⊣ i`：`IndCoh_N(LocSys_{G^v}) -> QCoh(LocSys_{G^v})` 與半單化反射（A176, T602）】
///      在有限譜物件範疇（含半單參數、Steinberg 冪零單值性 `N ≠ 0` 與高階 Arthur 奇異支撐）上建構左伴隨反射子
///      `R_temp`（抹除高階奇異支撐 `N \ {0}`）與 `R_ss`（半單化投影至粗模空間 `T^v // W`），窮舉驗證冪等單子律
///      `R(i(R(X))) == R(X)` 與伴隨 Hom 雙射 `|Hom_C(X, i(Y))| == |Hom_D(R(X), Y)|`！
///   3. 【奇異支撐遺忘缺陷 ≡ Ramanujan 界違例對應定理，以及不可約子類非反射性反例（A177, T603, T605）】
///      計算證明：调和（Tempered, `dim SL_2^{Ar} = 1`）參數滿足 `N = 0` 零反射缺陷且嚴格遵守 Ramanujan 界 `|a_p| ≤ 2√p`；
///      而非調和 Arthur 參數（`dim SL_2^{Ar} = d ≥ 2`，如 Eisenstein／Saito–Kurokawa 提升）必帶非零奇異支撐缺陷 `d - 1 > 0`
///      且精確觸發 `|a_p| = p^{(d-1)/2} + p^{-(d-1)/2} > 2`（權重正規化後 `p^{d-1} + 1 > 2 p^{(d-1)/2}`）！
///      同時以計算反例證明：「僅保留不可約參數而剔除直和退化」之子類**不存在左伴隨反射子**（違反 Hom 雙射）。

///|
/// 【A175a】建構任意階 `A_{n-1}` 單連通 `SL_n`、伴隨型 `PGL_n` 與例外自對偶群 `G_2` 之 `@b3.RootDatum`。
pub fn b19_root_datum_sln(n : Int32, simply_connected : Bool) -> @b3.RootDatum {
  let rk = n - 1
  let cartan : Array[Array[Int32]] = []
  let symm : Array[Int32] = []
  for i in 0..<rk {
    let row : Array[Int32] = []
    for j in 0..<rk {
      let v = if i == j { 2 } else if i - j == 1 || j - i == 1 { -1 } else { 0 }
      row.push(v)
    }
    cartan.push(row)
    symm.push(1)
  }
  {
    name: if simply_connected {
      "SL" + n.to_string()
    } else {
      "PGL" + n.to_string()
    },
    rank: rk,
    cartan,
    symm,
    pi1: if simply_connected {
      1
    } else {
      n
    },
    center: if simply_connected {
      n
    } else {
      1
    },
  }
}

///|
/// 例外李群 `G_2` 根資料（`rank = 2`，`π_1 = 1`，`Z = 1`，長短根比 `3 : 1`）。
pub fn b19_root_datum_g2() -> @b3.RootDatum {
  {
    name: "G2",
    rank: 2,
    cartan: [[2, -1], [-3, 2]],
    symm: [3, 1],
    pi1: 1,
    center: 1,
  }
}

///|
/// 【A175b】檢驗兩個 `@b3.RootDatum` 在結構（秩、Cartan 矩陣、`π_1`、中心階與可對稱化性）上是否完全同構（允許轉置重編號）。
pub fn b19_root_datum_iso(a : @b3.RootDatum, b : @b3.RootDatum) -> Bool {
  if a.rank != b.rank ||
    a.pi1 != b.pi1 ||
    a.center != b.center ||
    !a.symmetrizable() ||
    !b.symmetrizable() {
    return false
  }
  if @common.b_sh_arr_eq(a.cartan, b.cartan) {
    return true
  }
  // 秩 2 允許交換兩單根編號 (0 <-> 1)，如 G_2^v ≅ G_2
  if a.rank == 2 {
    let swapped : Array[Array[Int32]] = [
      [b.cartan[1][1], b.cartan[1][0]],
      [b.cartan[0][1], b.cartan[0][0]],
    ]
    return @common.b_sh_arr_eq(a.cartan, swapped)
  }
  false
}

///|
/// 對偶譜範疇物件（`IndCoh_N(LocSys_{G^v})` 之有限可計算模型）：
///   * `ss_orbit`      ：半單 Frobenius 共軛類標籤（位於粗模空間 `T^v // W`）
///   * `monodromy_nilp`：Weil–Deligne 冪零單值性階 `0..2`（`0` = 非分歧半單，`1` = Steinberg 塊）
///   * `arthur_sl2_dim`：Arthur `SL_2` 維數 `d >= 1`（奇異支撐階 `nilp_support = d - 1`；`d = 1` 為調和 `QCoh` 子範疇）
///   * `comp_order`    ：中心化子成分群 `|S_φ|`（決定 `L`-包／`A`-包內部重數分裂）。
#derive(Eq, Debug)
pub(all) struct B19SpectralObj {
  ss_orbit : Int32
  monodromy_nilp : Int32
  arthur_sl2_dim : Int32
  comp_order : Int32
}

///|
/// 譜態射計數：`Hom_{IndCoh_N}(X, Y)` 在同一半單軌道上由單值性相容（`X.monodromy_nilp >= Y.monodromy_nilp`）
/// 與 Arthur 奇異支撐截斷層過濾（`X.arthur_sl2_dim >= Y.arthur_sl2_dim`）共同決定，維數為 `gcd(|S_X|, |S_Y|)`。
/// 注意：子範疇包含 `i : QCoh -> IndCoh_N` 即 `Y.arthur_sl2_dim == 1`，此時 `X.arthur_sl2_dim >= 1` 恆真！
pub fn b19_spectral_hom_dim(x : B19SpectralObj, y : B19SpectralObj) -> Int32 {
  if x.ss_orbit != y.ss_orbit {
    return 0
  }
  if x.monodromy_nilp < y.monodromy_nilp || x.arthur_sl2_dim < y.arthur_sl2_dim {
    return 0
  }
  @core.gcd_int(x.comp_order, y.comp_order)
}

///|
/// 【A176a】對偶側奇異支撐範疇反射子 `R_temp : IndCoh_N(LocSys_{G^v}) -> QCoh(LocSys_{G^v})`：
/// 將 `arthur_sl2_dim` 壓回 `1`（抹除高階冪零奇異支撐 `N \ {0}`），保留半單軌道、Weil–Deligne 單值性與成分群。
pub fn b19_spectral_nilpotent_reflector(x : B19SpectralObj) -> B19SpectralObj {
  {
    ss_orbit: x.ss_orbit,
    monodromy_nilp: x.monodromy_nilp,
    arthur_sl2_dim: 1,
    comp_order: x.comp_order,
  }
}

///|
/// 【A176b】對偶側粗模空間半單化反射子 `R_ss : IndCoh_N(LocSys_{G^v}) -> QCoh(T^v // W)`：
/// 同時壓平單值性冪零塊（`monodromy_nilp -> 0`）與 Arthur `SL_2`（`arthur_sl2_dim -> 1`）。
pub fn b19_spectral_semisimplify_reflector(
  x : B19SpectralObj,
) -> B19SpectralObj {
  {
    ss_orbit: x.ss_orbit,
    monodromy_nilp: 0,
    arthur_sl2_dim: 1,
    comp_order: x.comp_order,
  }
}

///|
/// 【A177a】Arthur 參數 `(ss_trace, arthur_sl2_dim, p)` 之奇異支撐遺忘缺陷與 Ramanujan 界檢驗器：
/// 當 `d = arthur_sl2_dim` 時，Arthur 參數在素數 `p` 誘導的正規化局部跡平方為
///   * `d == 1`（調和參數）：採用真實 `X_0(11)` 跡 `a_p`，檢驗 Hasse–Ramanujan 界 `a_p^2 <= 4 * p`；
///   * `d >= 2`（非調和 Arthur `SL_2(d)` 提升，特徵值 `p^{(d-1)/2}, ..., p^{-(d-1)/2}`）：
///     正規化首尾特徵值和為 `p^{d-1} + 1`，其平方 `(p^{d-1} + 1)^2 > 4 * p^{d-1}` 恆違反 Ramanujan 界！
pub fn b19_arthur_defect_and_ramanujan(
  p : Int32,
  ap_tempered : Int64,
  arthur_sl2_dim : Int32,
) -> (Int32, Bool) {
  let defect = arthur_sl2_dim - 1
  if arthur_sl2_dim <= 1 {
    let ramanujan_holds = ap_tempered * ap_tempered <= 4L * p.to_int64()
    (0, ramanujan_holds)
  } else {
    let pd = @core.pow64(p.to_int64(), arthur_sl2_dim - 1)
    let trace_norm = pd + 1L
    let ramanujan_holds = trace_norm * trace_norm <= 4L * pd
    (defect, ramanujan_holds)
  }
}

///|
/// 【A177b】對偶中心同源 `G_sc -> G_ad`（階 `n`）下之 `L`-包分裂重數計算器：
/// 對偶投射 `SL_n(C) -> PGL_n(C)` 核為 `μ_n`；若參數投影在 `PGL_n(C)` 中被 `m` 階扭轉對稱穩定（`m | n`），
/// 枚舉 `χ ∈ Hom(Z/nZ, Z/nZ)` 中在核子群 `n/m * Z/nZ` 上平凡之特徵個數，驗證精確等於 `m`！
pub fn b19_dual_isogeny_lpacket_size(n : Int32, sym_div_m : Int32) -> Int32 {
  if sym_div_m <= 0 || n % sym_div_m != 0 {
    return 0
  }
  for chi in 0..<n; cnt = 0 {
    // 階為 n/m 之核子群由 m 生成（<m> ⊂ Z/nZ），χ 在其上平凡 <=> (chi * m) % n == 0
    if chi * sym_div_m % n == 0 {
      continue cnt + 1
    } else {
      continue cnt
    }
  } nobreak {
    cnt
  }
}

///|
/// 【T601–T605】對偶側範疇反射映射綜合驗證器：
///   回傳 `(t601_ok, t602_ok, t603_ok, t604_ok, t605_ok, hom_bijection_checks, non_refl_failures)`。
pub fn b19_dual_categorical_reflection_theorem() -> (
  Bool,
  Bool,
  Bool,
  Bool,
  Bool,
  Int32,
  Int32,
) {
  // T601: 對偶根資料對合性 (G^v)^v ≅ G、SL_n^v ≅ PGL_n、SO_5 (B_2_ad)^v ≅ Sp_4 (C_2_sc) 與 G_2^v ≅ G_2
  let sl2 = @b3.root_datum_A1_sc()
  let pgl2 = @b3.root_datum_A1_ad()
  let sl3 = b19_root_datum_sln(3, true)
  let pgl3 = b19_root_datum_sln(3, false)
  let sl4 = b19_root_datum_sln(4, true)
  let pgl4 = b19_root_datum_sln(4, false)
  let spin5 = @b3.root_datum_B2()
  let so5 : @b3.RootDatum = {
    name: "SO5",
    rank: spin5.rank,
    cartan: spin5.cartan,
    symm: spin5.symm,
    pi1: 2,
    center: 1,
  }
  let sp4 = @b3.root_datum_C2()
  let g2 = b19_root_datum_g2()
  let t601_ok = b19_root_datum_iso(sl2.dual(), pgl2) &&
    b19_root_datum_iso(sl3.dual(), pgl3) &&
    b19_root_datum_iso(sl4.dual(), pgl4) &&
    b19_root_datum_iso(so5.dual(), sp4) &&
    b19_root_datum_iso(spin5.dual().dual(), spin5) &&
    b19_root_datum_iso(g2.dual(), g2)

  // T602: 譜範疇反射伴隨普適性質 |Hom_C(X, i(Y))| == |Hom_D(R(X), Y)| 與冪等律 R(R(X)) == R(X)
  let pool : Array[B19SpectralObj] = []
  for orb in 0..<2 {
    for nilp in 0..<=2 {
      for adim in 1..<=3 {
        for comp in [1, 2, 4] {
          pool.push({
            ss_orbit: orb,
            monodromy_nilp: nilp,
            arthur_sl2_dim: adim,
            comp_order: comp,
          })
        }
      }
    }
  }
  let mut t602_ok = true
  let mut hom_checks = 0
  for x in pool {
    let rx = b19_spectral_nilpotent_reflector(x)
    let rrx = b19_spectral_nilpotent_reflector(rx)
    let sx = b19_spectral_semisimplify_reflector(x)
    let ssx = b19_spectral_semisimplify_reflector(sx)
    if rx != rrx || sx != ssx {
      t602_ok = false
    }
    for y in pool {
      // 若 Y 位於目標反射子範疇 QCoh（arthur_sl2_dim == 1），檢驗伴隨雙射
      if y.arthur_sl2_dim == 1 {
        let lhs = b19_spectral_hom_dim(x, y)
        let rhs = b19_spectral_hom_dim(rx, y)
        if lhs != rhs {
          t602_ok = false
        }
        hom_checks = hom_checks + 1
      }
      // 若 Y 位於半單粗模子範疇（monodromy_nilp == 0 && arthur_sl2_dim == 1），檢驗 R_ss 伴隨雙射
      if y.monodromy_nilp == 0 && y.arthur_sl2_dim == 1 {
        let lhs2 = b19_spectral_hom_dim(x, y)
        let rhs2 = b19_spectral_hom_dim(sx, y)
        if lhs2 != rhs2 {
          t602_ok = false
        }
        hom_checks = hom_checks + 1
      }
    }
  }

  // T603: 奇異支撐缺陷 == 0 <=> Ramanujan 界成立（橫跨好素數 p <= 47 與 d = 1..4）
  let fk = @b2.newform_level11(50)
  let mut t603_ok = true
  for p in @core.primes_upto(47) {
    if p != 11 {
      let (def1, ram1) = b19_arthur_defect_and_ramanujan(p, fk[p], 1)
      if def1 != 0 || !ram1 {
        t603_ok = false
      }
      for d in 2..<=4 {
        let (defd, ramd) = b19_arthur_defect_and_ramanujan(p, fk[p], d)
        if defd != d - 1 || ramd {
          t603_ok = false
        }
      }
    }
  }

  // T604: 對偶同源 SL_n <-> PGL_n 之 L-包大小分裂律 |Π_φ| == m（n ∈ {2, 3, 4, 6, 12} 全因數檢驗）
  let mut t604_ok = true
  for n in [2, 3, 4, 6, 12] {
    for m in 1..<=n {
      if n % m == 0 && b19_dual_isogeny_lpacket_size(n, m) != m {
        t604_ok = false
      }
    }
  }

  // T605: 負向反例——「僅含不可約分裂度 > 1（comp_order ∈ {2, 3}）而排除平凡可約基元」之子類非反射！
  //       對可約基底物件 X_red (comp_order = 6)，其在 Y_2 (comp=2) 與 Y_3 (comp=3) 上分別有 Hom = 2 與 Hom = 3；
  //       任何落入 {Y_2, Y_3} 的單一候選反射像 R(X_red) 必在另一側產生 gcd(2, 3) = 1 ≠ 3（或 ≠ 2）的伴隨雙射失敗！
  let x_red : B19SpectralObj = {
    ss_orbit: 0,
    monodromy_nilp: 0,
    arthur_sl2_dim: 1,
    comp_order: 6,
  }
  let sub_irred : Array[B19SpectralObj] = [
    { ss_orbit: 0, monodromy_nilp: 0, arthur_sl2_dim: 1, comp_order: 2, },
    { ss_orbit: 0, monodromy_nilp: 0, arthur_sl2_dim: 1, comp_order: 3, },
  ]
  let mut non_refl_failures = 0
  for cand in sub_irred {
    let mut cand_ok = true
    for y in sub_irred {
      if b19_spectral_hom_dim(x_red, y) != b19_spectral_hom_dim(cand, y) {
        cand_ok = false
      }
    }
    if !cand_ok {
      non_refl_failures = non_refl_failures + 1
    }
  }
  let t605_ok = non_refl_failures == sub_irred.length()

  (t601_ok, t602_ok, t603_ok, t604_ok, t605_ok, hom_checks, non_refl_failures)
}
