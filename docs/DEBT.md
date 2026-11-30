# 除錯、去重、減債（批次十五收尾）

> 全部數字由 `cmd/tools` 產生，可重跑：
> `moon run cmd/tools --target native -- stats|audit|dups|deps --check`
> 快照：`docs/reports/DEBT_report.txt`。

## 一、把 Python 全部換成 MoonBit（零 Python 倉庫）

原本兩支腳本都靠「跑 `moon check`、用正則解析它的**人類可讀診斷文字**、再改檔案」：

| 舊 | 新 | 為何非換不可 |
|---|---|---|
| `tools/regen_deps.py`（235 行） | `cmd/tools/{deps,scan}.mbt` | 把編譯器輸出當 API，訊息一改就壞；且要 subprocess |
| `tools/qualify_test_uses.py`（110 行） | `cmd/tools/qualify.mbt` | 同上，且「改寫後重跑 check 驗證、失敗就還原」的迴圈極慢 |

新的 `cmd/tools` 是純 MoonBit 可執行程式，**自己做詞法分析**（`scan.mbt`：行註解、字串、
字串插值 `\{…}`、字元字面量、test 區塊），因此不需要 subprocess，也不需要外部程式。
`fs`／`args` 來自 `moonbitlang/x` 與 `moonbitlang/core/env`（`moon.mod` 已宣告）。

子命令：`deps`、`qualify`（都可加 `--check`）、`audit`、`dups`、`stats`、`why <套件>`。

兩個設計約束（讓它比舊腳本更可靠）：

1. **層級即契約**：`pkg_rank()` 明列 core(0) → common(1) → b1…b8(2–9) → b9…b15(10–15)
   → b12(16) → axioms(17) → reports(18) → cmd/main(19)。只允許「高 rank 指向低 rank」，
   所以 import 圖**不可能出現環**。舊腳本偶爾會寫出 `b3 → b6` 這種假弧，直接讓整個
   模組無法求解；現在這類弧在生成階段就被丟棄。
2. **語義比較**：`--check` 比的是「alias＋名稱」集合與「路徑＋別名」集合，不是文字。
   因此 `moon fmt` 想怎麼斷行都不會造成假漂移（舊腳本一定會和 fmt 打架）。

CI 現在會跑 `deps --check` 與 `qualify --check`，管路一旦漂移就紅燈。

## 二、清死碼（29 個函式）

`cmd/tools audit` 的定義是「宣告後**全倉零引用**」（入口 `main` 除外）。清除後重掃，
會暴露「只被死者引用」的第二層，共三輪收斂：

| 輪 | 刪除 |
|---|---|
| 1（15 個） | `b14_bool4`、`b14_cx_add`、`b14_cx_hom_total`、`b14_cx_shift`、`b14_f2_ker_dim`、`b14_i_star`、`b14_interior`、`b14_is_spectral`、`b14_j_upper`、`b14_m_circle_opens`、`b14_m_diamond`、`b14_m_disc_opens`、`b14_m_v`、`b14_strat_dual`、`b9_incl` |
| 2（5 個） | `b14_cx_dual`、`b14_cx_pad`、`b14_f2_diag`、`b14_m_disc`、`b9_top_poset` |
| 3（1 個） | `b14_chain_rev` |

另外刪掉我自己在批次十五留下的 `b15` 探針檔與 `b14_cx_shift` 的殘留引用
（`reports/report14.mbt` 的說明文字改成不指名函式）。

現況：**死碼 0**。

## 三、去重（4 份副本 → 1 份）

`cmd/tools dups` 把函式體正規化成 token 串（數值保留原文、字串保留內容、識別字原樣），
長度 ≥ 120 才比。首輪抓到 5 組，其中 3 組是**假陽性**（常數或字串不同），修好正規化後剩 2 組；
真重複只有一組 —— 陣列逐元素相等：

```
common/shared.mbt      : b_sh_arr_eq     (泛型 [T : Eq])
core/godel.mbt         : go_arr_eq       (Int32 版)
foundation/b12/kpm.mbt : b12_sigma_same  (Int32 版)
topos/b15/g13.mbt      : b15_arr_eq_i32  (Int32 版)
```

處理：把 `core.go_arr_eq` 升為泛型 `pub fn[T : Eq]`，其餘三處改成一行委派：

```moonbit
pub fn b_sh_arr_eq(a, b) { @core.go_arr_eq(a, b) }
```

`core` 是最底層，泛型實作放在那裡才能被所有套件共用。現況：**逐字重複 0 組**。

## 四、除錯

1. **`moon.pkg` 全數重算**：改用上述層級契約後，`zz_deps.mbt` 與 `moon.pkg` 由靜態分析
   決定，`deps --check` 回報 0 漂移；`moon check --deny-warn` 乾淨。
2. **`moonbitlang/x@0.5.9` 成為唯一外部依賴**（只用 `fs` 與 `env`），`.mooncakes/` 已加入
   `.gitignore`。
3. 詞法器修掉的三類地雷（每一類都曾讓分析結果錯得不明顯）：
   - 空白被當成 token（`fn` 後面接到的不是函式名而是 `Sym(' ')`）；
   - 字串插值 `"\{fmt6(x)}"` 裡的 `fmt6` 完全看不到，導致被判定為死碼；
   - 數字被正規化成同一個 token，讓「常數不同」的函式誤判為重複。
4. `pub fn[T : Eq] f` 這種**泛型宣告**一開始沒被解析（`[` 卡在 `fn` 與名字之間），
   導致 `b_sh_arr_eq` 之類的函式在別的套件眼裡「不存在」。

## 五、批次十六減債、負向構造清除與去重

1. **徹底刪除 5 項負面效果構造（0 殘留死碼）**：
   - 刪除 `B16RedTerm`、`b16_red_step`、`b16_red_mahlo_trace`、`b16_red_mahlo_theorem`（紅 Mahlo 非正規化宇宙）；
   - 刪除 `allow_m_elim` 與同時開啟內部子宇宙碼＋全域宇宙消去之負象限檢定；
   - 刪除 `b16_em_total_on` 與 `b16_em_axiomatic_mahlo`（反單調全域全性前提），改為局部內稟封閉 `b16_em_subuniv_closed`；
   - 刪除非獨立裁剪洩漏預宇宙 `b16_pre_universe`，改為 `Indpt` 內嵌門控 `b16_indpt_pre_universe -> Int32?`（非獨立一律回傳 `None`）；
   - 刪除 `IRSelfNeg`（負向自指構造器）。
2. **結構去重與核心生成器優化**：
   - 抽出共用子遮罩枚舉器 `b16_submasks(mask)`，統一 `mahlo_ops.mbt`（6,561 組紅藍染色）、`explicit_pred.mbt`（78,732 組環境擴張）與 `ir_pi_reflect.mbt`（五刻畫全等檢驗）三處子集枚舉迴圈；
   - 抽出 `b16_ir_decode_fam(a, bs)` 與 `b16_iird_alg_step`，消除 `IR` 與 `IIRD` 遞歸樣板重複；
   - 實作最小 Horn-Club O(1) 駐留核 `b16_min_club_of`、二分搜尋 OCF 閉包 `b16_ocf_bsearch`、共享子樹 DAG 記憶化摺疊 `b16_iird_cata_memo` 及修正 $\xi < M$ 含未坍縮 $M$ 時的 Buchholz 基本序列分支一致性（`b16_ocf_has_mahlo`）。

## 六、批次十七零債與演算法工程紀律

1. **套件層級嚴格無環**：新增 `pkg_rank("foundation/b17") = 19`（承接 `foundation/b16(18)` 並供應 `reports(20)`），`deps --check` 與 `qualify --check` 全程 0 漂移。
2. **零死碼、零重複**：新增 6 個模組檔案（72 個新規函式，涵蓋 12 大數學結構、`T526–T555` 與 `A126–A145`），重用 `@b14` 位元運算、`@b16` Mahlo/顯式數學基底與 `@axioms` 全域公理審計；`audit` 死碼 = 0，`dups` 重複 = 0（掃描 1,434 函式）。
3. **無分支切換與嚴格降階保證**：
   - 序數圖表基本序列 `b17_od_fund_seq` 對 $\mathcal{K}_i(\alpha) = \emptyset$ 的高階基數種子採取一致穿透規則，使 $|\mathsf{KP}\Pi_N| \cap \Omega_1$ 全程零分支切換歸零；
   - 證明樹序數圖表指派採用 **Hessenberg 自然和 $\oplus$**（`b17_od_hess_add`），消除普通序數加法左吞沒漏洞，確保每步切消皆嚴格降低 `<_0` 序數圖表。

## 七、批次十八全倉深度減債、跨套件去重與自遞迴死碼清除

1. **強化 `cmd/tools audit` 自遞迴死碼偵測（零誤判 `Type::method`）**：
   - 原本 `cmd/tools/main.mbt` 把函式本體對自身的遞迴呼叫也算進引用次數，導致「只有自己呼叫自己、外部零呼叫」的自遞迴死碼漏網；
   - 修正 `audit_cmd` 在 `fn_spans` 內排除小寫函式自呼叫（`!is_upper` 保守避開 `Type::method` 方法體內的同名結構體建構），立刻抓出並清除潛伏於 `foundation/b8/welling.mbt` 的自遞迴死碼 `b8reg_rank`（死碼 = 0）。
2. **全倉短函式體（`len >= 25`）深度掃描與跨套件去重（消除 9 個重複／薄包裝函式）**：
   - 在 `common/shared.mbt` 統一提供 `@common.b_sh_pow_i32(base, exp)` 與 `@common.b_sh_yn(b)`；
   - 刪除 `foundation/b7/cp4.mbt`（`b7_pow_int32`）、`topos/b13/gal13.mbt`（`b13_pow_int`）、`topos/b14/cat.mbt`（`b14_ipow`）三份重複整數冪實作並統一改用 `@common.b_sh_pow_i32`；
   - 刪除 `reports/report13.mbt`（`yn`）、`report14.mbt`（`b14r_yn`）、`report15.mbt`（`b15r_yn`）、`report16.mbt`（`b16r_yn`）四份重複 `"是"/"否"` 格式化函式並統一改用 `@common.b_sh_yn`（含 `report17.mbt` 與 `report18.mbt`）；
   - 刪除 `foundation/b12/kpm.mbt`（`b12_sigma_same`）與 `topos/b15/g13.mbt`（`b15_arr_eq_i32`）兩個純委派薄包裝，直接呼叫 `@common.b_sh_arr_eq`；
   - 實測全倉 **1,490 個函式**中，不僅 `dups`（`>= 120` 字元）重複群組為 **0**，連 `>= 25` 字元的短函式體重複群組亦降至 **0**！
3. **新增 `topos/b18`（層級 20）無環橋接拓撲斯與高階證明論**：
   - 同時重用 `@b9`（遺址覆蓋）、`@b10`（Čech $H^0$）、`@b13`（群胚疊）、`@b14`（空間拓撲、篩、鏈複形）、`@b16`（Mahlo / IIRD）與 `@b17`（$\Pi_n$-反射、Bagaria 衍生算子、Takeuti–Arai `B17Od`），零重複造輪子完成 `T556–T585` 與 `A146–A165`。

## 八、批次十九跨套件語義級去重、`@core.Rat` 升格與性能除錯

1. **消除全倉 9 個跨套件語義重複算術／公因數輔助函式（統一收斂至 `@core`）**：
   - 刪除 `common/shared.mbt`（`b_sh_pow_i32`）、`foundation/b8/catcore.mbt`（`b8_pow_int`）、`foundation/b8/welling.mbt`（`b8u_pow2_int`）、`topos/b15/g14a.mbt`（`b14_pow`）四份 `Int32` 冪次重造輪子，全倉 11 個套件統一改用 `@core.pow_int`；
   - 刪除 `foundation/b7/ffcurve.mbt`（`b7_ipow`）與 `foundation/b7/padichodge.mbt`（`b7_ipow_pow_int`），統一改用 `@core.pow64`；
   - 刪除 `foundation/b7/padicgeom.mbt`（`b7_gcd_i`）、`foundation/b8/toposw.mbt`（`b8w_gcd`）與 `topos/b18/mahlo_topos_landscape.mbt`（`b18_gcd_i32`）三份重複 `gcd`，統一改用 `@core.gcd_int`／`@core.gcd64`；
   - 為 `@core.Rat` 補齊 `#derive(Eq, Debug)`（因 `Rat::make` 恆正規化分母為正且互質，結構相等即數學有理數相等），消除手寫分子分母比較樣板。
2. **新增 `foundation/b19`（層級 21）無環統合朗蘭茲、拓撲斯與內部 Mahlo 對象化**：
   - 新增 7 個模組檔案（`T586–T620`、`A166–A186`，`PASS = 56`），直接重用 `@b1`（`Adele`、`Idele`、`SplitBundle`、`QSeries`）、`@b2`（`satake_power_sums`、`sym2_satake`、`x011_curve`）、`@b3`（`RootDatum`、`aut_a_pj`、`galois_a_pj`、`cusp_basis_sl2`）、`@b6`（Shtuka 樹 Hecke）、`@b12`（`b12_lc_complete`）、`@b16`..`@b18` 與 `@axioms`；
   - 性能除錯：將 `M_{24}(SL_2(Z))` Sturm 視界窮舉由 $3^6$ 對 `QSeries` 分配降維為 $5^3 = 125$ 組線性差分零空間判準，並控制大素數擴域 $GF(p^j)$ 點計數階數，使全套白盒測試於毫秒級完成。

## 九、驗收

| 檢查 | 結果 |
|---|---|
| `moon fmt --check` | 通過 |
| `moon check --deny-warn` | 0 error、0 warning |
| `moon test` | **266 / 266** |
| `moon run cmd/main` | **810** 行 `[PASS]`、0 行 `[FAIL]`（批次十九 `PASS = 56`） |
| `moon run cmd/synth --target native -- --deep` | `[ALL PHASES PASS]`（合成 **199** 組演算法與宇宙規格） |
| `deps --check` / `qualify --check` | 0 漂移 |
| `audit`（含自遞迴死碼偵測） | **死碼 0** |
| `dups`（及 `>= 25` 字元全倉掃描） | **重複 0**（已掃描 1,538 函式） |

## 九、批次二十大統一：新層級 `foundation/b20` 與零債收尾

1. **新增套件層級**：`pkg_rank("foundation/b20") = 22`，承接 `foundation/b19(21)` 並供應 `reports(23)`；
   `deps`／`qualify` 的 `--check` 全程 0 漂移。注意：`cmd/tools deps` 以「舊 `moon.pkg` 是否已含
   `pkgtype(kind: ...)`」判斷是否為可執行套件——初次手寫 `moon.pkg` 時若誤留 `pkgtype(kind: "library")`，
   工具會把 `foundation/b20` 當成主套件並在 `reports → b20` 上報「depends on main package」警告；
   已改回純 `import {}` 形式，警告消失。
2. **零死碼／零重複**：`audit` 死碼 = 0、`dups` 重複群組 = 0（掃描 1,564 函式）；
   新增 34 個具名宣告（b20_* 前綴），其中 11 個 `pub` 定理函式全被 `report20` 或白盒測試覆蓋。
3. **一次被計算推翻的手填常數**：T625b 初版憑「12 | 24 ⇒ 權 24 尖點空間 1 維」手填
   `R₂ = E₄⁶ − 156E₄³Δ + 144Δ²`，實跑 `q¹ = 5 ≠ 0`（正確常數應為 `d₃ = −1443`）；
   已改為**由 `q¹` 條件精確解得常數、再核 `q¹..q¹⁰` 全零**，並把「權 24 無非零尖點形式」
   降級為可判定的 `S₂₄` 視界行列式見證（`= 1 ≠ 0`）。此條留作紀律記錄：
   **常數一律由程式解出，不手填**。
4. **`moon test` 278 / 278**（新增 12 個 b20 測試與 `batch20_report` 契約測試），
   `moon run cmd/main` 全倉 `[PASS] = 825`、`[FAIL] = 0`。

## 十、批次二十一：六方向落地、`moon check` 專案級失敗排查與又一條被實算推翻的猜想

1. **新增套件層級**：`pkg_rank("foundation/b21") = 23`，承接 `foundation/b20(22)` 並供應 `reports(24)`；
   `reports/moon.pkg` 曾因「只加 import、報告未落地」而觸發 `unused_package`，
   在 `moon check --deny-warn` 下使整個專案 `failed when checking project`（而 `moon run` 仍可編譯）——
   記律：**先寫報告再用 import**，`unused_package` 是 `--deny-warn` 專案級失敗的常見元兇。
2. **新 CI 閘門**：`moon run cmd/tools -- synthesize --check`（判準 S1–S5，任一失敗 `abort()`）與
   `moon run cmd/synth -- --specs`（規格 I1–I4），兩者都加入 `.github/workflows/ci.yml`；
   報告行數驗收由 810 更新為 **849**，並保留 `PASS = 15`（批次二十）與新增 `PASS = 24`（批次二十一）的雙重錨。
3. **零死碼／零重複**：`audit` 死碼 0（刪除預留的 `b21_stab_histogram` 死碼與 `b21_snyder_table` 接入報告）、
   `dups` 重複群組 0（掃描 1,609 函式）。
4. **又一條手填常數被實算推翻**：
   * T628 閉路共軛類初版手填 `7`（按 `36/6` 的除法直覺），實算 **11** ——障礙的分類比階數比值精細；
   * T629 扇形 `H¹` 初版寫 `k − 1`，實算 `C(k,2)`；
   * T630 障礙堆格點數初版寫 `7`，實算 `3L`（`L = 4` ⇒ `12`）；
   * T638 軌道–穩定子第二分解初版寫 `6/2 + 6/6 = 4`，正確應為 `6/2 + 6/2 = 6`；
   * 反過來，本批初版**猜想**「細化時 `b₁ + b₂` 守恆」被 S4 閘門直接證偽（shell→cone `1 → 0`），
     改寫為**障礙搬遷**命題（`b₁ → b₂`、`χ` 0→1→2、捏合 `b₂ = n` 且非流形）。
   紀律沿用批次二十：**常數與猜想一律先跑再寫**。
5. **修正批次二十殘留**：`model_synthesis.mbt` 的 T625b docstring 由 `−48` 改為實算 `1`（並註明初版誤填）。
6. **驗收**：`moon test` **285 / 285**、`moon run cmd/main` `[PASS] = 849` / `[FAIL] = 0`、
   `stats` 28 套件 / 210 檔案 / 72,510 行。

## 十一、批次二十二：十二拼圖相變—湧現社會、跨批次語義去重與兩處幾何耦合實算修正

1. **新增套件層級**：`pkg_rank("foundation/b22") = 24`、`reports = 25`、`cmd/main = 26`、`cmd/tools = 27`、`cmd/synth = 28`、`cmd/emerg = 29`；`deps --check` 與 `qualify --check` 全程 0 漂移。
2. **兩處被實算糾正的幾何直覺**：
   * `T645` 雙三角共邊複形 `(0,1,2) ∪ (0,2,3)`：初版以為只在單邊 `(0,1)` 加 `+3` 即可由單錐 `(0,1,2)` 清零調和分量，實算發現共邊 `(0,2)` 的上邊界耦合使調和能量為 `27/8` 且殘留外環投影；改以局部上邊界渦旋 `[+1, +1, -1, 0, ...]` 見證，實算調和能量精確為 `3/1 → 0/1`。
   * `T647` 捏合複形 `pinch(5)` 消奇異手術：初版一次刪去所有含 `edge_deg > 2` 的三角面，實算發現子午輻條 `(i, 5)` 因同時鄰接兩枚北殼面與一枚貫軸面而具 `edge_deg = 3`，誤刪全部 15 面使 `b₂ = 0`；改為「迭代切除最大重數奇異軸（`max_deg = 5` 極軸 `(5,6)`）」，第一輪切去 5 枚貫軸面後全部子午邊重數自動降回 `2`，精確恢復 `(b₀,b₁,b₂) = (1,0,1)` 真流形。
3. **跨批次深度去重與減債（擴充 `cmd/tools dups --short` 全倉掃描 `≥ 25` 字元）**：
   * `sheaf_hodge_laplacian.mbt` 之 `b22_hodge_decompose_1form` 一階梯度投影直接委派 `b22_game_hodge_decompose_rat`，消除重複組裝 $L_0 = d_0^\top d_0$；`b22_game_hodge_orthogonality_theorem` 直接呼叫 `b22_coupled_game_flow`（`0/1` 與 `1/1`）；刪除 `b22_desingularize_pinch` 未使用參數 `nv`、消除 `egraph_ocf_grokking.mbt` 多餘 `ENPow2` 包裝分支與 `cmd/emerg` 未使用 `StringBuilder`；
   * 刪除 `foundation/b21/perm_sync.mbt` 重複函式 `b21_s3`（及 `b20_nonabelian_obstruction_count`、`b21_burnside_witness` 內手抄 `S₃` 陣列與 `let _ = s3` 死綁定），全倉統一重用 `@b20.b20_s3_perms()`，並把 `b21_burnside_witness` 由手填常數改為實際遍歷 `S₃` 計算不動點和；
   * 將 `foundation/b1/hitchin.mbt` 之 `spectral_genus` 由與 `hitchin_base_dim_closed` 逐字相同的閉式改為獨立 Riemann–Hurwitz 分枝覆蓋公式，使 `T26` 成為非循環數學檢驗，同時使全倉 `dups --short`（`≥ 25` 字元，掃描 **2,176** 函式）與預設 `dups`（`≥ 120` 字元，掃描 **1,660** 函式）雙雙達到 **重複群組 = 0**！
4. **驗收**：`moon test` **293 / 293**（WASM 與 native 雙目標全過）、`moon run cmd/main` `[PASS] = 879` / `[FAIL] = 0`、`cmd/emerg --check --sweep --society` 全綠、`audit` 死碼 = 0、`stats` **30 套件 / 219 檔案 / 75,736 行 / 2,367 頂層宣告（公開 2,120）**。
