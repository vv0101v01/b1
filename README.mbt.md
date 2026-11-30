# arena/langlands

**以 MoonBit 實作的「數學結構 → 定理 → 演算法」計算引擎。**

本專案不「陳述」定理，而是把每一條定理降為**可執行的整數／有理數等式**：程式跑完若無 `[FAIL]`，
定理即獲得計算見證；同時誠實標明哪些部分屬「框架假設」（超出有限模型、由文獻保證）。

- 二十二個批次、**T1–T664**（批次十三撤下 T449–T454 六條，現存 658 條）、**A1–A210** 條演算法、構造生成器與相變—湧現智能體社會引擎
- 每個批次都有可執行報告：`moon run cmd/main` 逐條輸出 `[PASS]` / `[FAIL]`；另有自主演算法合成戰役 `moon run cmd/synth --target native -- --deep` 與相變湧現掃描器 `moon run cmd/emerg --target native -- --check --sweep --society`
- `moon test`：**293 / 293**（含各批白盒測試與報告契約測試）
- `moon check --deny-warn` 與 `moon fmt --check` 皆乾淨（CI 把關）
- **倉庫零 Python**：依賴管路、死碼稽核、去重偵測全由 MoonBit 工具 `cmd/tools` 完成（見 `docs/DEBT.md`）
- 死碼 0、逐字重複的函式體 0（`moon run cmd/tools --target native -- audit|dups`）

## 快速開始

```bash
# 安裝 MoonBit 工具鏈
curl -fsSL https://cli.moonbitlang.com/install/unix.sh | bash
export PATH="$HOME/.moon/bin:$PATH"

moon check --deny-warn   # 靜態檢查（警告即錯誤）
moon test                # 全部白盒／黑盒測試
moon run cmd/main        # 印出批次一至二十二的完整實驗報告
```

## 批次總覽

| 批次 | 主題 | 定理 | 演算法 | 報告 PASS |
|---|---|---|---|---|
| 一 | 整體域 → 局部域 → 阿代爾環 → 伊代爾群 → 志村簇 → 旗簇／仿射格拉斯曼 → 主叢模疊 → 希欽纖維化 → 自守形式 → 自守表示 | T1–T59 | A1–A3 | 見 `docs/reports/REPORT_output.txt` |
| 二 | ℓ-進表示 → Frobenius → 阿廷 L → 自守 L → 函子性 → 基變換 → 自守誘導 → Jacquet–Langlands → 塞塔對應 → 模性定理 | T60–T119 | A4–A7 | `docs/reports/REPORT2_output.txt` |
| 三 | 朗蘭茲 C-群 → 代數自守表示 → 動機伽羅瓦群 → 霍奇–泰特分解 → 德拉姆／半穩定表示 → 完備化上同調 → 卡-朔消滅 → 局部-整體相容性 → 拉福格參數化 | T120–T160 | A8–A12 | `docs/reports/REPORT3_output.txt` |
| 四 | 算術鏡像對稱、Hasse 原理、Motivic L-函數、p-進 Hodge、潛在模性 | T161–T186 | A13–A18 | `docs/reports/REPORT4_output.txt` |
| 五 | 深層代數幾何與算術統計 | T187–T213 | A19–A23 | `docs/reports/REPORT5_output.txt` |
| 六 | 代數與算術結構 | T214–T239 | A24–A28 | `docs/reports/REPORT6_output.txt` |
| 七 | 相對朗蘭茲、p-進幾何、四維拓撲、synergetics | T214–T239 之後續 | A29–A38 | **PASS = 75**（`docs/reports/REPORT7_output.txt`） |
| 八 | 點函子／評估函子 → 拉回沿函子合成 → 餘極限與層化 → 格羅滕迪克宇宙 → 莫里塔等價 → 綜合高階範疇論 → 資訊瓶頸 | T240–T293 | A29–A38 | **PASS = 64，FAIL = 0**（`docs/reports/REPORT8_output.txt`） |
| 九 | 平展拓撲斯 → 預拓撲 → 遺址／篩 → 層化 → 柄／足夠多點 → 幾何態射 → 子拓撲斯 → 群作用拓撲斯 → 層上同調 → 吉羅定理 → 小生成集／有效等價關係 → 分類拓撲斯 | T294–T348 | A39–A48 | **PASS = 65，FAIL = 0**（`docs/reports/REPORT9_output.txt`） |
| 十 | 勒雷譜序列／高階直像 → ∞-遺址／高階吉羅公理 → 拓撲斯基本群／射影有限基本群 | T349–T380 | A49–A56 | **PASS = 51，FAIL = 0**（`docs/reports/REPORT10_output.txt`） |
| 十一 | 豪斯多夫／緊拓撲斯 → 局部／平展／連通幾何態射 → 依賴乘積／六運算 → 導出範疇／反常層／ℓ-進層 → cdh／非交換拓撲斯 | T381–T410 | A57–A64 | **PASS = 49，FAIL = 0**（`docs/reports/REPORT11_output.txt`） |
| 十二 | CZFM 不可達層級 → 存在性／反思雙視角 → 等一致性轉譯網路 → 哥德爾編碼 (T-IN)(L-IN) → 函數提取矛盾 → KPM／弱馬洛／多層塌縮 → n-馬洛・ω-馬洛 → Σ_n-正確／列維綱領 Λ／CU → **全域公理審計（LCT・Mahlo・LC）** | T411–T429 | A65–A75 | **PASS = 30，FAIL = 0**（`docs/reports/REPORT12_output.txt`） |
| 十三 | 拓撲格 → 內在遺址／外化／莫里塔等價 → 擬分離／局部閉合／纖維拓撲斯／平展下降 → 伽羅瓦拓撲斯／Frobenius／基變／Artin・DM 疊 → n-拓撲斯／截斷／凝聚 (∞,1)-拓撲斯／譜層 → 幾何順序／正則順序／內部張量積／內部 Hom／扭子 | T430–T448、T455–T461 | A76–A85 | **PASS = 37，FAIL = 0**（`docs/reports/REPORT13_output.txt`） |
| 十四 | 剛性拓撲／可容許覆蓋／譜空間／有限型拓撲／斯科特拓撲 → 左正合全子範疇／史崔特刻畫／2-單子性／可近範疇／正則範疇 → 反常 t-結構／中介擴張／相交上同調／格羅滕迪克對偶 → 𝔸¹-同倫不變性／動機上同調／函子幾何／下降資料 → 高階吉羅定理／∞-層化／有效群oid／穩定化／點空間 | T462–T484 | A86–A95 | **PASS = 33，FAIL = 0**（`docs/reports/REPORT14_output.txt`） |
| 十五 | 補洞（批次十三／十四殘餘 13 項：歸納法 × 反證法） → 小生成集／預層有效歸納／Čech 度 2／真反常截斷／IC 的 3^b／K^M_n／K₀ 表現／π₂／高階直像＋內部邏輯／群值 Čech／LES＋d₂／twistor／擬分離 | T485–T497 | A96–A105 | **PASS = 23，FAIL = 0**（`docs/reports/REPORT15_output.txt`） |
| 十六 | Mahlo 駐留算子／駐留反射紅／超限迭代／對角 Mahlo／正則閉合不動點／Fodor 不可達強化 → Mahlo 序數坍縮（OCF）+ 康托正規形 → 外部 Mahlo／一般歸納-遞歸 IIRD + 單一外部 Mahlo／開放內部 Mahlo／自主 Mahlo → 局部封閉 T₀(M)／嚴格獨立預宇宙／擴展直謂 Mahlo／嚴格正性 IR／Π-反射宇宙 → **CEGIS 位元合成／OCF 導引閉式超優化／前沿自動機 $4^{24}$ 計數／SCC-IIRD** | T498–T525 | A106–A125 | **PASS = 48，FAIL = 0**（`docs/reports/REPORT16_output.txt`） |
| 十七 | 對角 Mahlo 算子 $M^\Delta(X)$ → 可容許、$\Pi_n$-反射與 $\Pi^1_n$-不可描述譜系 → $\Pi_n$-反射序數與坍縮層級 → 顯式數學命名類與宇宙封閉圖 → 子宇宙碼與解碼函數依賴圖式 → 擴展直謂顯式數學 Mahlo 宇宙 → Bagaria 序數衍生拓撲與駐留反射（二進位跨距下界 $2^m$） → $\Pi_n$-反射向遞歸 Mahlo 歸約与分枝遞歸 Mahlo 消解 → Takeuti–Arai 序數圖表系統 $\mathrm{Od}(\Pi_N)$ → $\mathsf{KP}\Pi_{N+1}$ 切消坍縮與 $\Pi_{N+1}$-保守性 | T526–T555 | A126–A145 | **PASS = 50，FAIL = 0**（`docs/reports/REPORT17_output.txt`） |
| 十八 | 超馬洛與高階宇宙反射拓撲斯 → 全域截面黏合構造（Freyd Sconing $|\Omega_{\mathcal{G}}|=|\tau|+1$ 與 Artin 黏合重構） → 坍縮序數與良基歸納（層可達性 $\mathsf{TI}$ vs $\mathsf{WMP}$ 分離、Gentzen 跳躍、Beklemishev 蟲遊戲） → Mahlo 反射與拓撲斯統一圖景（孤立原子對偶、Cantor–Bendixson $\equiv M^k$、$|\Omega_{\neg\neg}|=2^{|\kappa|-|d_m|}$、Baez–Dolan 群胚基數） → $\Pi_n$-反射與高階語義封閉層級（Tarski 分層真值、$\Sigma_n$-初等包殼、對數視界與六路大統一） | T556–T585 | A146–A165 | **PASS = 50，FAIL = 0**（`docs/reports/REPORT18_output.txt`） |
| 十九 | 馬洛函子性反射（任意階 $\mathrm{Sym}^m$ 迴文對偶、Clebsch–Gordan、Plethysm） → 自守商空間 $G(F)\backslash G(\mathbb{A}_F)$ 小性框架（精確有理 Tamagawa 質量伸縮閉式、軌形歐拉基數） → 多宇宙橋接與 Langlands 語義網（四域閉迴路零單值性誤差、緊生成 Kan Resize） → 對偶側範疇反射映射（$\mathrm{IndCoh}_{\mathcal{N}}\to\mathrm{QCoh}$、奇異缺陷 $\equiv$ Ramanujan 違例、$L$-包分裂） → 反射與對偶雙向視角（Pontryagin 子商互換、反單調伽羅瓦概念格、Satake 雙向整矩陣） → 局部到全域反射貫通（Sturm 視界偽碰撞、Čech $\check{H}^1$ 阻礙二分） → 內部 Mahlo 宇宙與對象化對應（$\mathbf{Ext}\circ\mathbf{Obj}\simeq\mathrm{Id}$、Palmgren–Setzer 悖論分離與七路大統一） | T586–T620 | A166–A186 | **PASS = 56，FAIL = 0**（`docs/reports/REPORT19_output.txt`） |
| 二十 | 模型合成障礙群的邊界擴充：扇細化與核殘餘 H¹ 分級 → 局部逐片等價的拓撲反例 → 合成圖 Čech 障礙（圈秩）→ 線性空洞錐與不可補償下界 → 重疊核典範形式與 Sturm 視界邊界 → 群值障礙與非阿貝爾軌道計數 → 有限模型 Mahlo 閉合 | T621–T627 | A187–A193 | **PASS = 15，FAIL = 0**（`docs/reports/REPORT20_output.txt`） |
| 二十一 | 無損邊界擴充六方向落地：任意寬度置換同步（可解比例 1/w!）→ 扇形細化守門 H¹=C(k,2) → 障礙堆深度軸 → 環 holonomy 類 n mod 3 → 視界矩陣銳利性與 Int64 資料驅動窗口 → Snyder 視界表 → 四層觀測等效（必要非充分）→ 伽羅瓦對應計數與 Burnside → RP² 升維（H¹=H²=Z/2）→ 分層障礙譜（障礙搬遷 b₁→b₂）→ 證據分類帳與哥德爾殘餘分離 → 六判準 CI 閘門 | T628–T644 | A194–A200 | **PASS = 24，FAIL = 0**（`docs/reports/REPORT21_output.txt`） |
| 二十二 | 十二拼圖相變—湧現智能體社會：細胞層霍奇拉普拉斯與定點錐手術 → 任意圖 $(w!)^{-b_1}$ 同步與二維鏈環消奇異 → 博弈霍奇正交分解、紅皇后極限環相變 $\alpha_c=1/3$ 與同調旋度稅 → 主動認識論自由能推論、視界滲流結晶與 $B_4$ 拜占庭容錯 → 遺址重整化群與自組織臨界恆溫器（SOC）→ E-Graph OCF 坍縮、集體符號頓悟（Grokking）與 $w=10$ 多項式對齊 → 拓撲 MAP-Elites、開放內部 Mahlo 跨世代自舉與哥德爾誠實閉環 | T645–T664 | A201–A210 | **PASS = 30，FAIL = 0**（`docs/reports/REPORT22_output.txt`） |

每批的定理全集（含見證、反面見證計數、誠實性聲明）見 `THEOREMS*.md`。

## 程式結構

依角色分成套件（每個目錄一個 `moon.pkg`）；根目錄只剩入口與文件，不再平鋪上百個 `*.mbt`：

```
core/        純數學核心（整數／模算術、有限體、Rat）      core
common/      跨批次共用小工具                             common
foundation/  批次一至八、十二、十六、十七、十九至二十二   foundation/b1 … b22
topos/       批次九至十五、十八：b9..b11,b13..b15,b18     topos/b9 … b18
axioms/      全域公理（LCT／Mahlo／LC）與其自洽性審計     axioms
reports/     二十二批可執行報告 + 白盒測試（*_wbtest.mbt） reports
cmd/main/    可執行入口，依序印出二十二批報告              cmd/main
cmd/synth/   自主演算法合成與超優化戰役 CLI                cmd/synth
cmd/emerg/   相變掃描、湧現智能體社會與戰役規格 CLI        cmd/emerg
cmd/tools/   維護工具（MoonBit）：deps／qualify／audit／dups [--short]／stats／synthesize
docs/        theorems/（定理全集）、reports/（報告輸出快照）
```

- 依賴方向單向無環：`core → common → foundation/b1…b8 → topos/b9…b15 → foundation/b12 → axioms → foundation/b16 → foundation/b17 → topos/b18 → foundation/b19 → foundation/b20 → foundation/b21 → foundation/b22 → reports → cmd/main → cmd/tools → cmd/synth → cmd/emerg`。
- 跨套件名稱集中寫在每套件的 `zz_deps.mbt`（同套件多檔各寫 `using` 會 `[4051] declared twice`）；
  由 `moon run cmd/tools --target native -- deps` 以靜態分析維護，勿手改。
- 只在 `test` 區塊使用的跨套件名稱寫成 `@alias.name`（`cmd/tools qualify` 自動改寫）。
- **倉庫內沒有 Python**：維護腳本全部是 MoonBit（`cmd/tools`），見 `docs/STRUCTURE.md`。
- 命名約定：批次 n 的函式以 `b{n}_` / `b{n}{字母}_` 開頭（例：`b9_cech_h`、`b9r_line`）。
- 目錄歸類理由詳見 `docs/STRUCTURE.md`。

## 工程紀律

- **精確性**：見證一律是整數、精確有理數、BigInt 十進位位數，或殘差 < 1e-12；不使用「取樣成立」。
- **誠實分層**：每條定理標「計算所得」或「框架假設」；反面見證逐條計數（例：批次九 T306 → 3、T321 → 12；批次十 10 例，見 `docs/theorems/THEOREMS10.md`；批次十一 11 例，見 `docs/theorems/THEOREMS11.md`）。
- **公理誠實**：全域公理不靠宣告成立，而是降為有限模型上的可反駁檢核；找不到反例才 `[PASS]`，
  且「哥德爾殘餘」（G2 的 Con、有限域的馬洛性）一律顯式標記為永不可得（見 `docs/theorems/THEOREMS12.md`）；批次十三把 21 個拓撲斯／疊論名詞降為有限可判定模型，逐條列出七項殘餘缺口，並在除錯去重階段
   **主動撤下 6 條判定恆真／循環的定理**（見 `docs/theorems/THEOREMS13.md`）；
   批次十四把 23 個同倫／反常／無窮名詞降為有限可判定模型，並列出八項框架假設與
   一個**被計算推翻的猜想**（K^M₂(F₅) = ℤ/2 → 實算為 0，見 `docs/theorems/THEOREMS14.md`）；
   批次十五以**歸納法與反證法**補上批次十三／十四殘留的 13 個缺口（度 1 → 度 2、n = 1 → 對 n、
   影子 → 真截斷），並修正 b14 的兩處實作錯誤（`cx_ok` 的 δ² 乘積順序、映射錐的底部度偏移），
   見 `docs/theorems/THEOREMS15.md`；
   批次十六完成全一致 Mahlo 算子與高階反射宇宙譜系（刪除負向不一致紅宇宙、反單調全域 `Total_v`、非獨立洩漏 `pre` 與負自指構造器，
   實作 Mahlo 駐留反射紅、Buchholz OCF + 康托正規形、一般歸納-遞歸 IIRD + 單一外部 Mahlo 宇宙三大生成器，見 `docs/theorems/THEOREMS16.md`）。
- **零死碼**：未使用的函式會被測試覆蓋或移除；`moon check --deny-warn` 保證無未用變數與可達性問題。
- **CI**：GitHub Actions 依序執行 `moon fmt --check`、`moon check --deny-warn`、`moon test`，
  並要求報告輸出不含任何 `[FAIL]`。

## 授權

見 `LICENSE`。
