# 專案結構（目錄歸類說明）

本專案原先在倉庫根目錄平鋪約 127 個 `.mbt` 檔與 20 餘份文件。現在依「角色」分成
套件（MoonBit package），每層都有 `moon.pkg` 宣告依賴，根目錄只留入口與文件。

```
core/            純數學核心（無內部依賴）
  arith.mbt        整數／模算術、質數、sigma、Rat 等
  galois.mbt       有限體、置換群等

common/          跨批次共用小工具（單一實作，避免複製貼上）
  shared.mbt       b_sh_* 字串／陣列輔助

foundation/      算術與表示論地基（批次一至八）
  b1/  整體域→局部域→阿代爾環→伊代爾群→志村簇→旗簇→主叢模疊→希欽→自守形式→自守表示
  b2/  ℓ-進表示、Frobenius、阿廷 L、自守 L、函子性、基變換、模性
  b3/  朗蘭茲 C-群、代數自守表示、動機伽羅瓦群、霍奇–泰特、卡-朔消滅
  b4/  純動機、動機 L-函數、塞爾模性、模性提升
  b5/  弦圖高斯馬可夫、非交換弦圖／完美樹譜序列、解空間不動點
  b6/  導出代數幾何、辛疊、分次哈密頓、超凱勒／鏡像
  b7/  B₄ 四值雙格、快葉射影循環卷積、哈肯–茲萬齊格快慢分離
  b8/  點函子、拉回、餘極限與層化、格羅滕迪克宇宙、莫里塔等價
  b12/ 批次十二：CZFM 不可達層級、哥德爾編碼與可證性、KPM／馬洛／塌縮、列維綱領、朗蘭茲約束
  b16/ 批次十六：Mahlo 駐留算子／駐留反射紅／超限迭代／對角 Mahlo／Catalan 正則閉合不動點／Fodor 不可達強化、
       Mahlo 序數坍縮（OCF）+ 康托正規形、外部／IIRD + 單一外部 Mahlo／開放內部／自主 Mahlo 宇宙、
       顯式數學局部封閉 T₀(M)／嚴格獨立預宇宙／擴展直謂 Mahlo、嚴格正性 IR／Π-反射宇宙、
       自主演算法合成與超優化引擎（CEGIS 位元並行／OCF 導引閉式超優化／前沿自動機／SCC-IIRD）
       （6 檔：mahlo_ops／mahlo_ocf／universes_tt／explicit_pred／ir_pi_reflect／auto_synth）
  b17/ 批次十七：對角 Mahlo 算子 M^Δ(X)、可容許／Π_n-反射／Π^1_n-不可描述譜系、Π_n-反射序數與稀疏化坍縮層級、
       顯式數學命名類與宇宙封閉圖、子宇宙碼與解碼函數依賴圖式、擴展直謂顯式數學 Mahlo 宇宙 EM_EP(M)、
       Bagaria 序數衍生拓撲與駐留反射結構、Π_n-反射向遞歸 Mahlo 歸約、分枝遞歸 Mahlo 消解、
       Takeuti–Arai 序數圖表系統 Od(Π_N)、KPΠ_{N+1} 切消坍縮與 Π_{N+1}-保守性
       （6 檔：diag_indesc／pi_collapse_topo／em_graphs_mahlo／pi_mahlo_resolve／od_pi_n／kppi_conservativity）
  b20/ 批次二十：模型合成障礙群的邊界擴充——扇細化與核殘餘 H¹ 分級、局部逐片等價的拓撲反例、
       合成圖 Čech 障礙（圈秩）、線性空洞錐（不可補償障礙 ≥ k−4）、重疊核典範形式、Sturm 視界邊界、
       群值障礙與非阿貝爾軌道計數、有限模型 Mahlo 閉合（1 檔：model_synthesis）
  b21/ 批次二十一：無損邊界擴充六方向落地——任意寬度置換同步與閉路共軛類、扇形細化守門 H¹=C(k,2)、
       障礙堆深度軸與環 holonomy 類 n mod 3、視界矩陣銳利性與 Int64 資料驅動窗口、Snyder 視界表、
       四層觀測等效、伽羅瓦對應計數與 Burnside、RP² 升維、分層障礙譜（障礙搬遷）、
       證據分類帳與哥德爾殘餘分離、六判準 CI 閘門（6 檔：perm_sync／view_axis／galois_action／
       stratified_barrier／axiom_align／synthesis_criteria）
  b22/ 批次二十二：十二拼圖相變—湧現智能體社會——精確有理細胞層霍奇拉普拉斯、任意圖 (w!)^{-b₁} 同步與二維鏈環消奇異、
       博弈霍奇分解與紅皇后極限環相變 α_c=1/3 及同調旋度稅、主動認識論自由能推論與視界滲流結晶及 B₄ 拜占庭隔離、
       遺址區塊重整化群與自組織臨界恆溫器（SOC）及臨界變慢二階奴役、E-Graph 等式飽和 OCF 坍縮與集體符號頓悟及 w=10 多項式對齊、
       拓撲 MAP-Elites 踏腳石與開放內部 Mahlo 跨世代自舉及哥德爾誠實閉環
       （6 檔：sheaf_hodge_laplacian／game_hodge_mechanism／active_epistemic_horizon／rg_soc_criticality／egraph_ocf_grokking／coevolution_mahlo_society）
  b19/ 批次十九：馬洛函子性反射（Sym^m 迴文對偶、Clebsch–Gordan、Plethysm）、自守商空間 G(F)\G(A_F) 小性框架（精確有理 Tamagawa 質量）、
       多宇宙橋接與 Langlands 語義網（四域閉迴路零單值性誤差、緊生成 Kan Resize）、對偶側範疇反射映射（IndCoh_N→QCoh、Ramanujan 缺陷）、
       反射與對偶雙向視角（Pontryagin 子商互換、反單調伽羅瓦概念格、Satake 雙向整矩陣）、局部到全域反射貫通（Sturm 視界、Čech H^1 阻礙）、
       內部 Mahlo 宇宙與對象化對應（Ext∘Obj 伴隨等價、Palmgren–Setzer 悖論分離與七路大統一）
       （7 檔：mahlo_functorial_refl／automorphic_quotient_smallness／multi_universe_langlands_web／dual_categorical_refl／refl_duality_bidir／local_to_global_refl／internal_mahlo_objectification）

topos/           拓撲斯與高階範疇（批次九至十五、十八）
  b9/  平展拓撲斯、預拓撲、篩／遺址、層化、柄、吉羅定理、分類拓撲斯
  b10/ 勒雷譜序列、高階直像、∞-遺址、拓撲斯基本群
  b11/ 豪斯多夫／緊拓撲斯、六運算、導出範疇、反常層、ℓ-進層、cdh
  b14/ 批次十四：剛性拓撲／可容許覆蓋、譜空間、斯科特拓撲、左正合全子範疇、
       2-單子性、可近／正則範疇、反常 t-結構／IC／Serre 對偶、𝔸¹-同倫／Milnor K₂／下降、
       吉羅／∞-層化／有效群oid／穩定化／點空間（linalg、space、rigid、cat、derived、motivic、infty、models）
  b13/ 批次十三：拓撲格、內在遺址與外化、莫里塔等價、幾何態射、伽羅瓦拓撲斯與基變、
       內部張量積／Hom、扭子（5 檔：grid／geom13／gal13／infty13／inner）
  b15/ 批次十五（補洞）：對批次十三／十四的 13 個缺口以歸納法＋反證法補完——
       小生成集／預層有效／Čech 度 2／真反常截斷／IC 的 3^b／K^M_n／K₀ 表現／π₂／
       纖維拓撲斯＋內部邏輯／群值高階下降／映射錐與 LES／CP³ 與 twistor／擬分離
       （4 檔：g14a／g14b／g13／g13b，只依賴 topos/b14）
  b18/ 批次十八：超馬洛與高階宇宙反射拓撲斯（LT 核 vs 駐留膨脹模態、Veblen 超馬洛、Streicher 強迫與 Sh_¬¬）、
       全域截面黏合構造（Freyd Sconing Set ↓ Γ、|Ω_G|=|τ|+1、Artin 黏合重構與黏合宇宙 NBE）、
       坍縮序數與良基歸納（層可達性 TI vs WMP 分離、Gentzen 跳躍、良基超限遞迴、Beklemishev 蟲遊戲與桿歸納）、
       Mahlo 反射與拓撲斯統一圖景（Bagaria 空間拓撲斯、孤立原子對偶、Cantor–Bendixson ≡ M^k、|Ω_¬¬|=2^{|κ|−|d_m|}、Postnikov 截斷與 Baez–Dolan 群胚基數）、
       Π_n-反射與高階語義封閉層級（Tarski 分層真值、Lévy Σ_n-初等包殼、對數視界與六路大統一）
       （5 檔：hyper_mahlo_topos／global_section_gluing／collapsing_wf_ind／mahlo_topos_landscape／pi_n_semantic_closure）

axioms/          全域公理與自洽性審計（批次十二的 GA-1／GA-2／GA-3）
  axioms.mbt     LCT／Mahlo／LC 公理清單、有限模型檢核、三完備與哥德爾殘餘標記

reports/         二十二批可執行報告（`render_report*` / `report*`）與白盒測試（`*_wbtest.mbt`）
cmd/main/        可執行入口：依序印出批次一至二十二的完整報告
cmd/synth/       自主演算法合成與深度檢證戰役 CLI（`--deep` 模式自動合成 199 組演算法與宇宙規格）
cmd/emerg/       相變掃描、跨世代湧現智能體社會與 RTX 6000 戰役規格匯出 CLI（`--check` / `--sweep` / `--society` / `--export-spec`）
cmd/tools/       維護工具（見下）
docs/
  theorems/      各批定理全集 THEOREMS*.md（批次十三至二十二見 THEOREMS13.md … THEOREMS22.md）
  reports/       各批報告的歷史輸出快照 REPORT*_output.txt
```

## 套件依賴方向（無環）

```
core → common → foundation/b1 … b8 → topos/b9 → b10 → b11 → b13 → b14 → b15 → foundation/b12 → axioms → foundation/b16 → foundation/b17 → topos/b18 → foundation/b19 → foundation/b20 → foundation/b21 → foundation/b22 → reports → cmd/main → cmd/tools → cmd/synth → cmd/emerg
```

`reports` 依賴所有前置套件，`cmd/main` 只依賴 `reports`；反向依賴一律禁止
（早期版本的「報告測試放在模組套件裡」就會造成 b9→reports→b9 的循環，已移除）。

## `zz_deps.mbt` 是什麼

MoonBit 的跨套件名稱只能透過檔案頂端的 `using @alias { … }` 匯入，而**同一套件
的多個檔案各自寫 `using` 會觸發 `[4051] declared twice`**。因此每個套件都有一個
集中放別名的檔案 `zz_deps.mbt`，內容由 `cmd/tools`（MoonBit 程式，見下）以靜態分析維護。

## 維護腳本

**全倉零 Python**：原本的兩支腳本（`tools/regen_deps.py`、`tools/qualify_test_uses.py`）
已改寫成 MoonBit 可執行程式 `cmd/tools`。關鍵差別是它們不再呼叫 `moon check` 並解析
其人類可讀的診斷文字，而是**自己做詞法分析**（`scan.mbt`，處理註解／字串／插值／
test 區塊）——因此不需要 subprocess，也不需要外部程式。

```bash
moon run cmd/tools --target native -- deps      # 維護 zz_deps.mbt 與 moon.pkg
moon run cmd/tools --target native -- deps --check
moon run cmd/tools --target native -- qualify   # 只在 test 中使用的名稱 → @alias.name
moon run cmd/tools --target native -- qualify --check
moon run cmd/tools --target native -- audit     # 死碼清單（減債用）
moon run cmd/tools --target native -- dups      # 逐字重複的函式體（≥120 字元；加 --short 掃描 ≥25 字元）
moon run cmd/tools --target native -- stats     # 行數／宣告數
moon run cmd/tools --target native -- synthesize --check  # 合成判準守門 S1–S5
moon run cmd/tools --target native -- why topos/b14       # 為何要 import 某套件
```

`deps` 的兩條設計約束：
1. **層級即契約**：`pkg_rank()` 明列 core → common → b1 … b8 → b9 … b15 → b12 → axioms
   → b16 → b17 → topos/b18 → b19 → b20 → b21 → b22 → reports → cmd/main → cmd/tools → cmd/synth → cmd/emerg；只允許由高 rank 指向低 rank，因此 import 圖**不可能有環**。
2. **語義比較**：`--check` 比較的是「alias＋名稱」的集合與「路徑＋別名」的集合，
   不是文字，所以 `moon fmt` 要怎麼斷行都不會造成假漂移。

注意：MoonBit 的 unused-import 分析不計 `test` 區塊內的引用，所以「只在測試裡用到」
的跨套件名稱若留在 `using` 會永遠被回報 `unused_value`；正確做法是測試內寫
`@alias.name`，這也是 `cmd/tools qualify` 做的事。
