# Lean 支援証明を turtle_boundedness の証明に適用する可能性 (考察)

作成: 2026-10-16 (LeanAssist v1.0 と同時)。対象: turtle_boundedness (公開版 [transreal/pt_turtle](https://github.com/transreal/pt_turtle)) の
2 つの定理 — ペンローズ菱形タイル張り上のタートル・プログラムの **有界性** (定理 3/4: 59 プログラム) と **非有界性** (定理 5/6: 18 プログラム) — および関連パッケージ (CellularAutomata.wl / TurtleTiling.wl / BlockingNimCA.wl) の計算結果。

## 1. 現状の信頼基盤

現在の証明は「数学的議論 (proof_sketch.md, proof_unbounded.md)」と「有限の計算的検査」からなる。計算部分は 3 系統の独立実装 (Python numpy/CUDA、独立に書かれた `indep_check.py`、Wolfram Language `lib.wl` / `TurtleTiling.wl`) が一致することで信頼されている。これは「多数決による信頼」であり、

* 3 実装が **同じ仕様の読み違い** を共有していれば検出できない、
* 実装の正しさと数学的議論の正しさ (帰納法・補題の適用条件) が別々に査読されている、

という弱点がある。Lean を入れる目的は、(a) 有限検査を **カーネル検証された 1 本の検査器**に置き換えること、(b) 数学的議論のうち **組合せ的・帰納的な骨格**を形式化して、残る「信頼する命題」を明示的な公理 (axiom) の短いリストにすることである。

## 2. 非有界性の証明 (pass-substitution 証明書) の分解

| 構成要素 | 内容 | Lean での扱い | 難易度 | 状態 |
|---|---|---|---|---|
| Z[ζ] の厳密算術 | 5 整数ベクトル mod (1,1,1,1,1)、φ 倍・36° 回転 | 構造体 `Z5` と計算可能関数。`decide` 向き | 低 | **実装済** (`TurtleO2_template.lean`) |
| 置換 σ と標準三角形の子フレーム | 子 = ρ^k(標準子) + t | 計算で検証 (`framesOK`) | 低 | **実装済・検証済** |
| O3 (表の閉包・整合) | 型・偶奇・子の存在・slot の相違 | 計算 (`checkO3`) | 低 | **実装済・検証済** |
| O2 (ポート恒等式 (a)(b)(c)、各偶奇類の最低 2 レベル) | 整数算術の等式 320 本 | 計算 (`checkO2`)。`decide +kernel` が **6.8 s**、依存公理は `propext` のみ。port/pass 族は id の平衡二分探索木 `BTree` で引く (`Cert.index`、2026-10-16 索引化): 最大の証明書 cert_SRSRSRSRSSR (780 pass・1560 port) は線形探索では 600 s でタイムアウトしていたが **95 s** で Proved (propext のみ) | 低 | **実装済・検証済** (全 22 証明書の結果は O2_results.md) |
| 補題 1 (u_{m+2} = φ²u_m + c の 2 レベル一致 ⇒ 全レベル一致) | 一般的な加法群上の補題 | `AddGroup V` 上の `affine_unique` (写像 M : V → V は任意、線形性不要) と偶奇類版の系 `parity_class_unique` / `parity_class_unique'` (Mathlib、`lean/turtle/AffineRecurrence.lean`) | 低 | **実装済・検証済** (2026-10-16)。`affine_unique` は公理無し、系は propext / Quot.sound のみ (omega)。`LeanCheckFile` で約 8 s |
| O1 (基底レベル B のシミュレーション) | 標準超タイル X_B 内のタートル走行、N(π,B) | `lean/turtle/TurtleO1_template.lean`: 三角形列挙 (`subdivide` を B 回)、正の三角形 → 所有菱形 (A, B, B+C−A, C) (ghost half)、辺キー (座標を詰めた整数) の平衡二分探索木、走行 (燃料 = (N+1)·|prog|)。向きは `C − A = ρ^{±θ}(B − A)` で厳密判定。木の健全性 (キーの範囲・狭義単調・要素数) を検査器自身が確認 | 中 | **実装済・検証済** (2026-10-16)。cert2_SSSR_1p_1 (B=6、偶奇 0 の 30 pass 族、S 移動 444、三角形 233/377 枚、辺 ≤ 756) を `decide +kernel` **27 s**、公理 propext のみ。`native_decide` は約 2 s (v4.30 では補助公理 `<thm>._native.native_decide.ax_1_1` が付く)。反例 (N を 1 変える / 入口 port の座標を壊す) は Failed。最大の cert_SRSRSRSRSSR (B=8、390 pass、S 移動 14484) は kernel 5.0 分 / native 15.6 s。`LeanTurtleBaseSimulation[certFile]` |
| O4 (成長)・O6 (厳密漸化式、Cayley–Hamilton) | 整数行列の計算と線形漸化式の補題 | 計算部分は `lean/turtle/TurtleO46_template.lean` (素の Lean、O2/O1 テンプレートの後ろに連結): 各偶奇類の族を一度だけ表 (id の `BTree`、値 = 子の入口 id) にし、N(π,m) を `o1Data` の N(π,B) から N(π,m+1) = Σ_子 N(子,m) で層ごとに再計算 (長さは表と同じ形の木で、表の上の写像で 1 レベル上げ、今のレベルだけを次へ渡す畳み込み。証明書 JSON の N は使わない)、各根について O4 (自分の 2 レベル展開に μ ≥ 1 回現れ、展開が μ より多い)、偶奇類全体の 2 レベル恒等式 N(m+2) = M N(m)、閉じた漸化式 N(r,m+2) = a N(r,m) + b と N(r,m₀) を dim M + 3 ステップ検査 (`checkO46`)。毎レベル評価する関数 (`get`・`sumOf`・`step`・`twoLevelOK`) は再帰子 `BTree.rec`/`List.rec` と原始演算 `Nat.ble`/`Nat.beq`/`Nat.add` で書き、コード生成用の構造的再帰の双子 (`…Impl`、同じ分岐) と等しいことを `@[csimp]` 定理で証明 (`native_decide`・`#eval` は双子を走らせる。4 定理とも公理は Quot.sound のみ)。論理部分は `lean/turtle/CayleyHamiltonRecurrence.lean` (Mathlib): `Matrix.aeval_self_charpoly` で軌道 x(s+1) = M x(s) の線形汎関数が特性多項式の漸化式を満たすこと (`charpoly_recurrence`)、dim M + 1 ステップで閉じた漸化式が全ステップに伸びること (`affine_of_initial`; 論文の dim M + 2 の形 `affine_of_initial'`、単項漸化式の形 `monic_recurrence_zero`) | 低〜中 | **実装済・検証済** (2026-10-16)。cert2_SSSR_1p_1 の根 4 (鈍角 +、奇数レベル、dim M = 30): N = 202, 874, 3562, 14314, …、N(m+2) = 4 N(m) + 66 を 33 ステップ、O4 は展開 21 個中 2 回。`decide +kernel` **2.4 s** (畳み込み版、旧版 9.8 s)、公理 propext のみ。反例 (b を 1 変える / N₀ を 1 変える / 基底の N(5,B) を 1 変える / 基底の N(5,B) を欠く) は Failed。Cayley–Hamilton 側は 7 定理 Proved、公理 propext / Classical.choice / Quot.sound、約 11 s。`LeanTurtleRecurrence[certFile]`。22 本全ての根が閉じた漸化式 N(m+2) = 4 N(m) + b を持つことは Python で確認済 (b = −6 … 1727)。最大の cert_SRSRSRSRSSR (根 788、dim M = 390、393 ステップ、N = 3446, 14390, 58166, …、N(m+2) = 4 N(m) + 606、O4 は展開 133 個中 1 回) も **`decide +kernel` 160 s・作業集合のピーク 15 GB で Proved、公理 propext のみ** (2026-10-16 夕、`LeanTurtleRecurrence` 経由でも 159.6 s で Proved; `native_decide` は 16.6 s)。中規模の cert_SSRSRSR (dim M = 198、201 ステップ) は kernel 44 s・4.4 GB。旧版 (毎レベル `stepLevel` で族を絞り込み、merge sort で長さの木を作り直す) は最大の証明書で 462 s 後に異常終了し、直接実行で作業集合が約 41 GB まで増えていた。原因は「全レベルの木を抱え込むこと」というより、kernel が簡約途中の項をすべてキャッシュ (`whnf`/`whnf_core`) に保持し、メモリが生きているデータでなく簡約の総量に比例して増えること: dim 198 の実測で 1 ステップ (2 レベル) 当たり旧版 0.32 GB・3.1 s、そのうち 2 レベル恒等式の分は 11%。表を一度だけ作る畳み込みで 62 MB、毎レベルの関数を再帰子と原始演算で書いて 15 MB・0.2 s、さらに比較を `Nat.ble`/`Nat.beq` に、O1 データの網羅 (`coversBase` の線形探索、最大の証明書で 1 GB) を基底ベクトルの構成に置き換えて最大の証明書で準備 3.1 GB + 1 ステップ 30 MB |
| H(m) の帰納法 | O1〜O3 と補題 1 から全レベルの通過性質 | `lean/turtle/PassInduction.lean` (Mathlib、群の基本だけ): 構造体 `PassSystem` が pass 族 (偶奇・型・子 (slot, 族)・port)、配置された超タイル、標準超タイル、G_{j,m}、菱形・所有・crossing の行き先 `enters`・次の crossing `next` と、幾何の事実 (等長写像での同変性・sub-tile での局所性・所有の細分・子は親の sub-tile・port の漸化式・G_{j,m+2}(Φx + d) = Φ G_{j,m}(x) + ρ_j d) をフィールドに持つ。`H_all`: O1 (H(B))・O2 (各偶奇類の最低 2 レベル)・O3 (閉包)・長さの漸化式・補題 2 (出口性質、明示的な仮定 `hL2`) ⇒ ∀ m ≥ B, H(m)。O2 は補題 1 (`parity_class_unique`) で全レベルに持ち上げる (`O2At_lift`)。2 レベル漸化式 `N_two_level` (O6 の M)、決定性 `distinct` (定理 U(1) の「状態が相異」) も同じファイル | 中 | **実装済 (抽象構造上、2026-10-16)**。23 定理 Proved、公理 propext / Quot.sound のみ、約 7 s。玩具模型 `toy` (2 族) が全フィールドと `H_all` の全仮定を満たす (`toy_H`) ので仮定は両立する (定理は空虚でない)。補題 2 の仮定を外すと Failed。具体的なペンローズ置換での `PassSystem` の実装と、decide で検査した Bool (O1/O2/O3/O46) から `H_all` の仮定への橋渡しは下の「健全性補題」「具体化」の行 (2026-10-16 夜、済) |
| 補題 2 (出口性質 O5) | 実距離・球・角 ≥ 36° を使う平面幾何 | **証明書側 (条件 (i)–(iii)) は `lean/turtle/TurtleO5_template.lean`** (素の Lean、O2 テンプレートの後ろに連結): ポートの affine 形、子三角形の辺 UW のうち (i) y が開線分 φ^{n₀}U—φ^{n₀}W 上 (Z[ζ] で平行判定、0 < s < 1)、(ii) 置いた辺 G_j(U)G_j(W) が膨らませた親の辺の上 (閉線分)、(iii) min(\|y − φ^{n₀}U\|, \|y − φ^{n₀}W\|) ≥ (1.903 + \|c\|)/sin 36° + 0.05 となるものがあることを検査 (`checkO5`)。距離と内積は 4·Re(u v̄) = A + B√5 (A, B ∈ ℤ) として整数で持ち、符号は A² と 5B² の比較で決める。平方根は Lean で計算しない: Mathematica が sin 36° の有理下界 s (検査: s > 0, 8s² ≤ 5 − √5) と各 pass の \|c\| の有理上界 ĉ (検査: 4ĉ² ≥ 4\|c\|²) を証人として出し、(iii) は有理数 need = (1.903 + ĉ)/s + 1/20 との比較 \|·\|² ≥ need² で判定する。幾何補題本体 (球が親三角形と子の中でしか交わらない) は Mathlib の Euclidean geometry での形式化が必要 | 証明書側: 低 / 幾何: **高** | **証明書側は実装済・検証済** (2026-10-16 夕)。cert2_SSSR_1p_1 (60 pass) を `decide +kernel` **5.1 s**、公理 propext のみ、最小の余裕 1.887 (verify_cert_exact.py の値と一致)。反例 (\|c\| の上界を半分にする / sin 36° の下界を 3/5 にする / port δ を 1 変える) は Failed。全 22 証明書の結果は O5_results.md。`LeanTurtleExitProperty[certFile]`。幾何補題本体は当面は明示的な公理 (`PassInduction.lean` の仮定 hL2; 定理 U(1) の Lean 版では証明書ごとの公理 `TurtleGeom.exitProperty_<証明書>`、下の公理の表) |
| 定理 U (1): 決定性と状態の相異 | 有限オートマトン的議論 | 形式化可能 | 中 | **実装済** (2026-10-16): 決定性の核 (出口で終わる区間の crossing は互いに相異) を `PassInduction.distinct` として抽象構造上で証明。周期と N → ∞ の結合は下の「定理 U (1) の残り」の行 (2026-10-16 夜) |
| 健全性補題 (検査器の Bool → Prop) | decide で検査した Bool から `H_all` の仮定と O4/O6 の命題へ | `lean/turtle/CheckerSoundness.lean` (Mathlib、テンプレート 3 本・PassInduction・CayleyHamiltonRecurrence の後ろに連結): `BTree.ofList_sound` (`ofList` が成功すれば `find` はリストの要素をちょうど引く: merge sort は置換、木の中順走査は整列済みリストの部分列で長さが等しい)、`findPort_iff`/`findPass_iff` (`Cert.index`)、`checkO3_sound` (O3 を命題に)、`model_O2At`/`model_O2` (O2 ⇒ モデルの恒等式 (a)(b)(c) を各偶奇類の最低 2 レベルで)、`model_H_base` (O1 ⇒ H(B): 検査器の supertile・所有菱形・辺キーの木はモデルのもの、走行 `run` はモデルの軌跡 `trace`)、`checkO46_sound`/`root_recurrence` (検査器の長さベクトル = モデルの長さ、O4 と閉じた漸化式を dim M + 3 ステップ)、`model_H_all` (検査器 + 補題 2 ⇒ ∀ m ≥ B, H(m)) | 中〜高 | **実装済・検証済** (2026-10-16 夜)。190 定理、sorry 無し。`TurtleSound.unbounded`・`model_H_all` の公理は propext / Classical.choice / Quot.sound / `TurtleGeom.edgeUnique`、`root_recurrence_all`・`checkO46_sound` は標準の 3 つだけ。テンプレートが暗黙にしていた前提 (フレームが標準のもの、偶奇が 0/1、**O1 の入口 port の座標が辺キーの範囲内**: 範囲外だとキーが所有菱形のキーと衝突しうる) は `checkSide` で別に decide |
| 具体化 (`PassSystem` の実装) | Z[ζ] 座標・σ・所有菱形・等長写像・タートルの一歩で `PassSystem` を作る | `TurtleSound.turtleSystem c prog o1`: 点 = ℤ⁴ (基底 1, ζ, ζ², ζ³; 検査器の `Z5` から `toPt`、φ 倍・36° 回転は ℤ⁴ の線形写像)、crossing = (tail, head, 命令番号)、入る菱形 = 有向辺 head → tail、所有 = 正の向きの細三角形 (A, B, C) の菱形 (A, B, B+C−A, C)、タイル = (型, レベル, 等長写像 x ↦ ρ^k x + t)、子フレーム = 4 つの標準三角形の `stdFrames` (全証明書共通の `frameData`)、G_{j,m}(x) = ρ^k x + φ^m φ⁻¹ t (m ≥ 1 で φ^{m−1} t; φ⁻¹ = φ − 1 で m = 0 でも漸化式が成り立つ)、タートルの一歩 `nextIn`、長さ = O1 の N(π,B) と N(π,m+1) = Σ N(子,m)。フィールドの扱いは下の表 | 中 | **実装済** (局所性 `next_sub` 以外のフィールドは公理なしで証明) |
| 定理 U (1) の残り: 周期と N → ∞ | 決定性 ⇒ 軌道は無限か周期 ≥ N/\|P\|、O4 で N → ∞ | `TurtleSound.SCross` (S 交差: 命令の番号が命令列の S の位置である crossing)、`TurtleSound.period_gt` (単射な crossing 写像 F が X の所有菱形への S 交差の上でタートルの一歩と一致すれば、S 交差から始まり出口で終わる長さ N の区間の入口の軌道は N 以内で繰り返さない: 軌道は無限か、周期が N 回の S 移動 (= N/#S(P) ≥ N/\|P\| 周) を超える)、`agree_all_unsat` (一致を全ての crossing の上で仮定すると単射性と両立しない)、`period_ge` (状態版: N+1 個の相異な状態 ⇒ 周期 ≥ N+1、鳩の巣)、`model_growth` (O4 ⇒ N(r,m+2) ≥ N(r,m)+1)、`root_recurrence_all` (O6 を Cayley–Hamilton で全レベルに) | 中 | **実装済・検証済** (2026-10-16 夜)。**2026-12-01 訂正**: 最初の版の `period_gt` は一致を所有菱形への全ての crossing の上で仮定していた。具体的なモデルではこの仮定は単射性と両立せず、周期の節は空虚だった (§8) |
| **定理 U(1) を 1 本に** | (公理) ⊢ 根の pass は任意に長い | `unbounded_SSSR_verified.lean` (生成、`LeanTurtleUnbounded[certFile]`): 定理 `TurtleUnbounded.cert2_SSSR_1p_1` (2026-12-01 の形): 根 4 の族 ρ について、型は正の鈍角 `(false, true)`、N(ρ,7) = 202、全ての奇数レベル m ≥ 7 で N(ρ,m+2) = 4 N(ρ,m) + 66、さらに全ての奇数レベル m = 7 + 2s で、標準超タイル X の中の pass は S 交差から始まり N(ρ,m) > s 回の S 移動の後に出口で終わり、X の任意の等長な写し g X について、g X の所有菱形への S 交差の上でタートルの一歩と一致する任意の単射な crossing 写像のもとで入口の軌道は N(ρ,m) 回目まで pass に一致し、N(ρ,m) 以内で繰り返さない | — | **Proved** (2026-10-16 夜、文を 2026-12-01 に訂正して再検査: 約 110 s、公理は同じ 5 つ)。最初の版は「任意の M に対しあるレベル m で … 任意の単射な crossing 写像の軌道は M 以内で繰り返さない」で、一致の仮定が満たせず周期の節が空虚だった (§8)。検査 4 本を `decide +kernel` (checkCertificate・checkO1・checkO46・checkSide) + 論理。全体で約 60 s、作業集合のピーク 4.8 GB。`#print axioms`: propext, Classical.choice, Quot.sound, **TurtleGeom.edgeUnique, TurtleGeom.exitProperty_cert2_SSSR_1p_1** |
| 定理 U(1) を全 22 証明書で | 同じ形の定理 `TurtleUnbounded.<証明書>` (根はどれも 1 つ・偶奇 1、N(m+2) = 4 N(m) + b、b = −6 … 1727) | `LeanTurtleUnbounded[certFile]` の生成ソースを `lake env lean` で 1 本ずつ、作業集合 20 GiB で kill (表は `lean/turtle/U1_results.md`)。比較用に `checkO1_ok` だけを `native_decide` にした計測用コピーも回した (保存しない・テンプレート不変) | — | **kernel のままでは 6/22 Proved** (2026-10-16 夜)。B = 6 の 5 本は 52〜63 s・4.2〜4.4 GiB、公理は期待どおりの 5 つ (b < 0 の cert_SLSR・cert_SLSRSLSR も特別な扱いなしで通る)。B = 8 は O1 の `decide +kernel` が単独 (Mathlib 無し) でも 171 s・19.45 GiB、U(1) ファイルではさらに約 2 GiB 必要で、10 本が 182〜192 s・20.0 GiB で kill (`-DElab.async=false` でも同じ)。cert_SSSRSR だけはメモリ逼迫で作業集合が削られた状態で 409 s で Proved、残り 6 本は未実行。**O1 だけ `native_decide` なら 22/22 Proved** (18〜238 s・1.9〜16.4 GiB、公理は 5 つ + `TurtleUnbounded.checkO1_ok._native.native_decide.ax_1_1`): O1 以外 (frames・O2/O3・O4/O6・側条件・健全性・論理) は全証明書で kernel が通る。kernel だけで B = 8 を通すには O1 を 20 GiB 未満の定理に分割して `checkO1 … = true` に組み立てる (別セッション) |
| 定理 U (2): hull のコンパクト性 | タイル空間の位相 | Mathlib にタイル空間は無い。引用事実として公理に | 高 | 公理 |
| 古典事実 (F1)〜(F3): 一意合成・反復性・三角形タイル張りと菱形タイル張りの対応 | 文献 (Solomyak 1998 等) | 公理 | — | 公理 |

### 公理 (定理 U(1) の Lean 版が依存するもの)

| 公理 | 主張 | 根拠・確認 |
|---|---|---|
| `TurtleGeom.edgeUnique τ m` (`CheckerSoundness.lean`) | 任意の型 τ・レベル m の標準超タイルで、所有菱形どうしは有向辺を共有せず、1 つの菱形の 4 辺も相異 | 古典事実 (F1)–(F3) (三角形タイル張りは菱形タイル張りから来る、菱形は向きの異なる 2 つの半分からなる) ⇒ 所有菱形は重ならず、菱形は反時計回りの各有向辺の左にある。基底レベル B では O1 の検査器が同じことを確認している (辺キーの `BTree.ofList`)。`#eval` でレベル 0〜6 の全 4 型を確認 (所有菱形 117/116/189/188 個 @ m = 6) |
| `TurtleGeom.exitProperty_cert2_SSSR_1p_1` (生成ファイル) | 補題 2 (出口性質): m ≥ 6 で H(m) なら、偶奇 m+1 の各族の最後の子の出口を親の標準超タイル (レベル m+1) に置くと、その crossing の先の菱形は親に所有されない | 論文の補題 2 (O5 の条件 (i)–(iii) + 平面幾何)。O5 は `TurtleO5_template.lean` で Lean 検査済。`#eval` で子レベル 6・7 (親レベル 7・8) の全 30 族を確認 |
| propext, Classical.choice, Quot.sound | Lean/Mathlib の標準公理 | — |

定理 U(2) (hull のコンパクト性) と、モデルが実際のタイル張りのタートルを表すこと (X の所有菱形の中ではタートルの動きが X だけで決まる) は公理にしていない: 後者は最終定理の仮定 (crossing 写像 F が g X の所有菱形への S 交差の上でタートルの一歩と一致する) として明示されている。この仮定を満たす単射な F が存在すること、および有向辺が重ならない菱形の集合 Q (タイル張りの菱形) の上のタートルの crossing 写像 `turtleMap prog Q` がその 1 つであることは、Lean の中で示した (§9、2026-12-01)。実際の Penrose タイル張りの菱形がそのような集合であり、各レベルの超タイルの写しを含むことは古典的事実で、Lean の外にある。

### `PassSystem` のフィールド (具体化 `TurtleSound.turtleSystem`)

| フィールド | 内容 | 扱い |
|---|---|---|
| `enters_act` | 入る菱形の同変性 | 証明 (`rfl`) |
| `owned_act` | 所有の同変性 | 証明 (等長写像は単射) |
| `next_act` | タートルの一歩の同変性 | 証明 (`nextIn_act`) |
| `next_sub` | 局所性: 入る菱形を所有する sub-tile の中では一歩は sub-tile の一歩 | **公理 `TurtleGeom.edgeUnique` から証明** (`nextIn_sub`) |
| `owned_sub` | 所有の細分 (sub-tile = 所有菱形の包含) | 証明 (`sub` の定義) |
| `child_sub` | 置いた子は親の sub-tile | 証明 (`child_sub`: 子フレームは `decide`、σ は等長写像と可換) |
| `portIn_rec`/`portOut_rec` | port(m+2) = φ² port(m) + δ (偶奇類の最低レベルから) | 証明 (`portCQ_rec`) |
| `G_rec` | G_{j,m+2}(φ² x + d) = φ² G_{j,m}(x) + ρ^{k_j} d | 証明 (`G_rec`) |
| (`H_all` の仮定) O1・O2・O3・長さの漸化式 | | 検査器から証明 (`model_H_base`・`model_O2`・`model_O3`・`model_N`) |
| (`H_all` の仮定) 補題 2 `hL2` | | **公理** (証明書ごと、`ExitProperty`) |

**結論 (非有界性)**: 「証明書の検査」は Lean カーネルで完結させられる (O1/O2/O3/O5/frames/O4/O6 は済み: cert2_SSSR_1p_1 で合わせて約 42 s、最大の証明書 cert_SRSRSRSRSSR でも合わせて約 9 分、公理 propext のみ)。**22 本すべての証明書で全義務を `decide +kernel` で検査済み** (2026-10-16 夕〜夜、1 プロセスずつ): O1 22/22 (B = 6 は約 27 s、B = 8 は 200〜303 s、合計と O4/O6 で 4733 s)、O4/O6 22/22 (根はすべて N(m+2) = 4 N(m) + b、b = −6 … 1727)、O5 22/22 (合計 369 s、余裕の最小 0.675)、O2/O3 22/22 (約 7 分)。表は `lean/turtle/obligations_results.md`・`O5_results.md`・`O2_results.md`。「議論」は補題 1・O6 の Cayley–Hamilton・H(m) の帰納・検査器の健全性・具体的な `PassSystem`・定理 U(1) まで形式化済みで、**定理 U(1) は cert2_SSSR_1p_1 について 1 本の Lean 定理 `TurtleUnbounded.cert2_SSSR_1p_1` になった** (約 60 s、公理は標準の 3 つと `TurtleGeom.edgeUnique` (所有菱形の非重なり)・`TurtleGeom.exitProperty_cert2_SSSR_1p_1` (補題 2) の 2 つだけ)。定理 U(2) まで含めても、残る信頼の対象は 補題 2 の幾何部分・非重なり・コンパクト性の数項目の公理に縮む。Python 2 本 + WL の多数決が「Lean 1 本 + 公理リスト」に置き換わる。同じ形の定理を 22 本すべてで作ると (2026-10-16 夜、`U1_results.md`)、kernel だけで通るのは B = 6 の 5 本と cert_SSSRSR (20 GiB の上限では B = 8 の O1 が収まらない)、O1 だけ `native_decide` にすれば 22/22。

## 3. 有界性の証明 (アトラスの閉包 + 超タイル内の網羅検査) の分解

| 構成要素 | Lean での扱い | 難易度 | 状態 |
|---|---|---|---|
| 30 コロナのアトラス A と σ 閉包 (正準形・回転同値) | 計算可能 (正準形は 10 回転の最小)。`decide`/`native_decide` | 低〜中 | **実装済・検証済** (2026-10-16)。`lean/turtle/TurtleBounded_template.lean` の `checkAtlas` (素の Lean、O2・O1 テンプレートの後ろに連結): 各エントリが中心のコロナであること (中心の 3 頂点で角の和が整数単位で 10 = 360°、全三角形が中心と頂点を共有)、エントリ同士が非同値、中心の子 t′ ⊂ σ(t_C) (80 個) のコロナが σ(C) の中で完全で、その正準形がアトラスにあること。正準形は「10 回転の最小」ではなく中心の枠 (中心の頂点 A → 0、脚 AB → 方向 0 へ平行移動・回転、三角形 (色・中心の印・3 頂点) を 1 つの Nat に詰めて整列; lib.wl `ptCoronaCanon` と同じ): 平行移動と 36° 回転の同値類の代表として同等で、最小化が要らない。WL 側 (`tbAtlas[]`、σ⁸(sun) から 2 s) のアトラスは check_atlas.wl の `atlas.wxf` と prove2.py の両方と集合として一致。`decide +kernel` **約 8 s** (lean 起動・テンプレート込み)、公理 propext のみ。反例 (エントリ 5 を抜く / エントリ 3 の三角形 2 を単位ベクトルずらす) は Failed。`LeanTurtleAtlasClosure[]`、生成ファイル `turtle_atlas_closed.lean` |
| 補題「閉包 ⇒ 完全性」の幾何部分 (corona(t′) ⊂ σ(corona(u))) | 平面幾何の事実。Lean では公理か、超タイルの閉集合性を抽象化して仮定 | 高 | 未着手 (公理)。テンプレートの冒頭に、検査器が前提とする事実 (エントリが合法なコロナ、この補題、F2、各三角形がその底辺の鏡像と組になる F3) として明記 |
| 反復性 (F2) | 公理 | — | 公理 |
| V(P, n): σ^n(C) 内の全 54,240 (n=7) 〜 938,200 (n=10) 初期状態の走行 | 計算量が大きい。`native_decide` (コンパイル済みコード、公理 `Lean.ofReduceBool` が増える) が現実的。`decide +kernel` は数万状態なら可能性あり | 中 | **実装済・検証済** ((SSR)* n = 7、2026-10-16)。`checkCorona` / `checkBounded prog n atlas certs periods` (アトラス閉包も含む): Mathematica (`tbBoundedData`、27 s) が各コロナの証明書 (使う菱形を 2 つの細三角形の番地 root·3ⁿ + Σ slotᵢ 3ⁿ⁻ⁱ で、軌道ごとの代表状態と周期、航行表と軌道の状態をキーの昇順で) を出し、Lean は番地から σⁿ(C) の三角形を置換で再計算 (正の三角形と底辺の鏡像の組であること)、全軌道を周期ぴったりで閉じるまで走らせ (S 移動が証明書の菱形から出たら escape で偽)、軌道で出会う状態と証明書の状態を (軌道, サイクル) で 1 対 1 に照合し、σⁿ(t_C) を自分で列挙して全始点が軌道上にあること・始点の周期の集合が述べた集合と一致することを検査する。54,240 始点・2,860 軌道 (使う菱形 31,330、軌道の状態 96,960)、周期 {10, 12, 28, 30, 50, 80, 100}、スペクトルは prove2.py (`proof2_SSR_n7.json`) と一致。**`native_decide` 16 s・0.4 GB** (公理 propext + `bounded_SSR_n7_verified._native.native_decide.ax_1_1`)。**`decide +kernel` も全 30 コロナで通る**: コロナごとの 30 定理を `set_option Elab.async false` で順に検査し (1 個 50〜78 s、メモリは定理ごとに解放)、アトラス閉包と組み合わせて同じ命題 `checkBounded prog 7 atlas certs periods = true` を証明、**33.7 分・作業集合のピーク 6.8 GB・公理 propext のみ** (生成ファイル `bounded_SSR_n7_kernel.lean`、lean.exe 直接実行)。反例 (軌道の周期を 1 変える / 軌道を 1 本抜く (始点が覆われない) / 細三角形の番地を 1 変える / 周期の集合から 100 を除く) は Failed。同じ経路で (SR)* n = 7 (周期 {3,…,7}、10.8 s)、(SRSRSRSSR)* n = 7 ({2, 10, 12, 26, 50}、14.5 s)、(SSRSRSRSRSSR)* n = 7 ({1, 5, 6, 13, 14, 25, 40}、16.2 s)、(SSRSSSSR)* n = 9 (360,920 始点・23,630 軌道・周期 13 個、WL 222 s + `native_decide` 168 s) も Proved、周期は results/proof2_*.json と一致。`LeanTurtleBoundedRun[prog, n]` |
| 結論の論理 (ステップ 3) | 形式化可能 | 中 | 未着手 |

**結論 (有界性)**: 検査部分は Lean に移せた。当初の見込み (規模的に `native_decide` が必要、信頼基盤に Lean コンパイラが入る) に反して、(SSR)* n = 7 は kernel だけで 34 分・7 GB で検証できる: 整列・探索木の構築・始点集合の決定を Mathematica の証明書 (順序・番地・軌道の代表) に任せ、Lean はそれを線形時間で確かめるだけにしたため。n = 9 以上 (始点 36 万〜94 万) は今のところ `native_decide` (n = 9 で 168 s)。それでも 3 実装多数決より強い (仕様が 1 本の定義として明文化される)。

## 4. CellularAutomata / BlockingNimCA 側の結果

* `BNMassConservedQ` (質量・重心の保存) は WL では `Expand[...] === 0` による多項式恒等式の証明。Lean では `if v < 0 then v + k else v` を含む整数恒等式として書き、定義を展開した後は `omega` だけで (Mathlib 無し、公理 propext/Quot.sound のみで) 検証できる — 実測済み (作例ノートブック §5)。一般オフセット (α, β, γ) と仮定 γ = 3(β − α) 付きの版も同じ。誤った規則 {1,2,4} では Lean が拒否する。
* `BNSymbolicEvolve` の「p ≥ P で全セルが一次式」という主張は Presburger 算術の範囲 (区分線形 + 整数) なので、ステップごとの主張は `omega` で検証できる。帰納法の骨格を Lean に書けば「全ての整数 p について」の定理になる。
* `IsReversiblePCA5` のような有限規則表の性質は `decide` で検証できる (LeanDataDefinitions で規則表を書き出す)。
* `TurtleTiling.wl` の navigation (`BuildTurtleNav`) と `lib.wl` の `ptNav` は同じ仕様 (辺キーの一致) なので、Lean 側の定義を 1 本書けば `wl_verify.wl` の独立検証を Lean 検証に置き換えられる。

## 5. 作業方式 (LeanAssist が提供するもの)

1. **Mathematica が証明書を計算し、Lean が検査する**: 多項式恒等式は Groebner 基底で `linear_combination` の係数を求め (`LeanPolynomialCertificate`)、Lean 側は `ring` で確認するだけにする。有限証明書は `LeanDataDefinitions` で Lean の `def` として書き出し、`decide` で検査する。
2. **Lean の診断を構造化して受け取る**: LeanLink の `LeanImportString` はエラー本文も `sorry` も報告しない。`LeanCheck` は `lean` を直接呼び、エラー・警告・`#print axioms` を解析して `sorryAx` / `Lean.ofReduceBool` の有無を必ず表示する。「Proved」は *エラー無し・sorry 無し* の意味。
3. **反例テスト**: 証明書を 1 か所壊して Lean が拒否することを確認する (`LeanTurtlePortIdentities[..., "Perturb" -> {portId, "delta", 1}]`)。検査器が空虚でないことの最低限の保証。
4. **Mathlib 版と素の Lean 版の使い分け**: 実数・`ring`・`linear_combination` は Mathlib (コンパイル約 10 s)、整数算術と `decide` は素の Lean (1 s 未満)。証明書検査は後者に寄せる。

## 6. 次の一手 (優先順)

1. ~~補題 1 を Mathlib の `AddGroup` 上で形式化~~ → 済 (`AffineRecurrence.lean`)。
2. ~~O1 の検査器~~ → 済 (`TurtleO1_template.lean`、`decide +kernel` 27 s)。B=8 の証明書も通る: cert_SSRSRSR (396 pass、S 移動 9480) は `native_decide` 8.5 s、cert_SRSRSRSRSSR (780 pass、偶奇 0 の 390 pass、S 移動 14484、三角形 2584 枚/型) は `native_decide` 15.6 s、`decide +kernel` **5.0 分** (propext のみ、作業集合 18 GB)。つまり最大の証明書でも O1+O2+O3+frames を kernel だけで約 7 分、O4/O6 (160 s) を足して約 9 分で検証できる。
3. ~~O4/O6~~ → 済 (`TurtleO46_template.lean` の計算 2.4 s (旧版 9.8 s) + `CayleyHamiltonRecurrence.lean` の論理)。O46 の定理は基底の長さ `o1Data` を信頼するが、その正しさは同じデータに対する O1 の定理が保証する (同じデータ部を共有する 2 つの定理)。
4. ~~H(m) の帰納法の形式化~~ → 済 (`PassInduction.lean`、抽象構造 `PassSystem` 上、補題 2 は仮定)。
5. ~~具体化と健全性補題~~ → 済 (`CheckerSoundness.lean`、2026-10-16 夜)。`TurtleSound.turtleSystem` (Z[ζ] 座標 ℤ⁴・σ・正の三角形の所有菱形・有向辺で表した菱形・等長写像・タートルの一歩) が `PassSystem` の全フィールドを満たす。予想より公理は少なく済んだ: 所有の細分 `owned_sub` は sub-tile を「所有菱形の包含」と定義すれば自明、子が親の sub-tile であること `child_sub` は子フレームの decide と σ・等長写像の可換性で証明でき、平面の位置関係として残ったのは局所性 `next_sub` に要る「標準超タイルの所有菱形は有向辺を共有しない」(`TurtleGeom.edgeUnique`) の 1 つだけ。健全性: O1 の検査器の supertile・所有菱形・辺キーの木・走行がモデルのものと一致すること (`model_H_base`)、O2/O3 (`model_O2`・`model_O3`)、O4/O6 (`checkO46_sound`、Cayley–Hamilton で全レベル `root_recurrence_all`)。検査器の小さな穴として、O1 の入口 port の座標がキーの範囲内かを検査器が確かめていなかった (範囲外ならキーが衝突しうる; 実データでは座標 ≤ 13 で実害なし) → `checkSide` で decide。PassSystem のフィールドの扱いと公理の一覧は §2 の表。
6. ~~補題 2 の不等式部分を Q(√5) の決定手続きとして Lean に移植~~ → 済 (`TurtleO5_template.lean`、2026-10-16 夕)。Q(√5) の有理演算は使わず、4 倍した内積を Z[√5] の整数対で持ち、平方根の代わりに Mathematica の有理数の証人 (sin 36° の下界、\|c\| の上界) を Lean が検査する。これで verify_cert.py の義務 O1–O6 の全部が Lean カーネルで検査できる (幾何補題本体は公理のまま明示)。
7. ~~定理 U(1) の残り~~ → 済 (2026-10-16 夜)。`period_gt`: 単射な crossing 写像 F (タイル張りのタートルは状態について全単射) が X の所有菱形への crossing でタートルの一歩と一致すれば、出口で終わる長さ N の区間の入口の軌道は N 以内で繰り返さない (軌道は無限か、周期が N 回の S 移動 = N/#S(P) ≥ N/\|P\| 周を超える); 状態版 `period_ge` (N+1 個の相異な状態 ⇒ 周期 ≥ N+1、鳩の巣)。O4 から N(r,m+2) ≥ N(r,m) + 1 (`model_growth`)。まとめた定理 `TurtleUnbounded.cert2_SSSR_1p_1` は「根 4 の pass は N(7) = 202、全ての奇数レベルで N(m+2) = 4N(m) + 66、任意の M に対し標準超タイルとその任意の等長な写しの中で M 回を超える S 移動の後に出口で終わり、その中でタートルと一致する任意の単射な crossing 写像の入口の軌道は M 以内で繰り返さない」(`LeanTurtleUnbounded[certFile]`、生成ファイル `unbounded_SSSR_verified.lean`)。モデルが実際のタイル張りのタートルを表すこと (所有菱形の中の動きは超タイルだけで決まる) は公理ではなく、この定理の仮定 (F が g X の中でタートルの一歩と一致) として明示した。他の証明書も `LeanTurtleUnbounded` で同じ形の定理を作れる (補題 2 の公理は証明書ごと)。**2026-12-01 訂正**: この項の `period_gt` と最終定理の文は最初の版のもので、一致の仮定が満たせなかった。現在の形は §2 の表と §8。
8. ~~大きな証明書の O4/O6 を kernel で~~ → 済 (2026-10-16 夕)。`checkO46` を畳み込み型に書き換えた: 各偶奇類の族の表を一度だけ作り、長さは表と同じ形の木を表の上の写像で 1 レベルずつ上げ、今のレベルだけを次へ渡す。毎レベルの関数は再帰子と原始演算 (`Nat.ble`/`Nat.beq`/`Nat.add`) で書き、構造的再帰の双子と `@[csimp]` 定理で native_decide も保つ。仕様 (O4、偶奇類全体の 2 レベル恒等式、閉じた漸化式を dim M + 3 ステップ) は変えていない。cert_SRSRSRSRSSR (dim M = 390) は `decide +kernel` 160 s・15 GB・propext のみ (旧版は 41 GB で未達)。効いたのは「前のレベルを捨てる」ことよりも簡約の総量を減らすこと: kernel は簡約途中の項をすべてキャッシュに残すので、毎レベルの整列・族の絞り込みをやめ (dim 198 の 1 ステップ 0.32 GB → 62 MB)、`brecOn`+`if` の構造的再帰を再帰子にした (→ 15 MB) のが主因。ステップ数を dim M + 1 に減らす案は仕様を変えるので採らなかった (減らせば最大の証明書で約 1% の短縮にしかならない)。
9. ~~有界性側: アトラス閉包の `decide` 化、V(P,n) の `native_decide` 化~~ → 済 (2026-10-16 夜、§3 の表)。アトラス閉包は `decide +kernel` 約 8 s、V(SSR, 7) は `native_decide` 16 s と `decide +kernel` 34 分 (どちらも同じ命題 `checkBounded prog 7 atlas certs periods = true`)。kernel を現実的にしたのは、(1) 探索木の要素を証明書がキーの昇順で与え、Lean は狭義単調の確認と一度の平衡木構築だけにする (燃料付き merge sort は 3276 件で 17 s、確認と構築は 0.8 s)、(2) 引く関数を再帰子と `Nat.ble`/`Nat.beq` で書く (`tfind`、`@[csimp]` の双子; O46 と同じ)、(3) 菱形の頂点を一度だけ点キー (Nat) にし、走行はキーだけで行う、(4) 細三角形を昇順の番地で共通の接頭辞を共有しながら計算する (σ⁷ で降下 11,466 回 → 2,820 回)、(5) データをリストリテラルでなく大きな Nat に詰める (下記 §7)。始点の網羅は Lean が σⁿ(t_C) を自分で列挙して確かめ、軌道の状態は (軌道, サイクル) の 1 対 1 照合で全部が検証済になる。
10. 有界性の残り: ステップ 3 (結論の論理) の形式化、「閉包 ⇒ 完全性」の幾何補題 (公理として明示)。V(P, n) を他のプログラム (proof_many.json の 59 本、n ≤ 10) に流すのは `LeanTurtleBoundedRun[prog, n]` でそのままできる (n = 9 で WL 222 s + native 168 s; n = 10 は始点 94 万)。n ≥ 9 の kernel 版は 1 コロナの証明書が 6〜7 倍になるので、コロナを分けて別プロセスで回す必要がある。

## 7. 制約と注意

* Wolfram/LeanLink 1.0.9 は Lean v4.30.0 に固定 (シムの ABI)。Mathlib もそれに合わせた版 (`~/src/mathlib4`, rev v4.30.0)。Lean/Mathlib を上げるときは LeanLink のシムを再ビルドする必要がある。
* `native_decide` を使った定理は `#print axioms` に補助公理が出る (Lean v4.30 では `<定理名>._native.native_decide.ax_1_1`、古い版では `Lean.ofReduceBool`)。論文で「Lean で検証した」と書くときは、カーネル検証 (`decide`) か コンパイラ信頼 (`native_decide`) かを区別して書く。
* O1 の kernel 検査の性能の要点: 辺の探索を線形探索にすると 444 回の S 移動 × 756 辺の Z5 比較で kernel には重い。座標を 1 つの `Nat` に詰めたキー (GMP 加速の比較 1 回) と平衡二分探索木 (深さ ≤ 10) で 27 s。整列・木の構築は燃料付きの構造的再帰で書く (整礎再帰の定義は kernel で簡約できない)。
* `decide +kernel` のメモリは「生きているデータ」ではなく「簡約の総量」に比例する: kernel の `whnf`/`whnf_core` は 1 つの宣言の検査が終わるまで途中の項をすべてキャッシュに残す (O1 の 5 分で 18 GB、旧 O46 で 41 GB)。前のレベルを捨てる畳み込みにしてもそれだけでは減らない。効くのは (1) 不変な計算 (族の絞り込み・整列・表) をループの外へ出すこと、(2) 内側のループを再帰子 (`BTree.rec`/`List.rec`) と原始演算 (`Nat.ble`/`Nat.beq`/`Nat.add`、`Bool.rec`) で書くこと (構造的再帰は `brecOn` と `PProd` の below を、`if` は `Decidable` 経由の簡約を毎回作るので約 4 倍)。再帰子の定義はコード生成できないので、同じ分岐の構造的再帰の双子を書いて `@[csimp] theorem f = fImpl` で等しさを証明すれば `native_decide`/`#eval` も使える (`noncomputable def f` でも、`f` を参照する計算可能な定義は csimp 置換でコンパイルされる)。`show` で `Bool.rec` を書くときは `(motive := fun _ => Nat)` を明示する (無いと "failed to elaborate eliminator")。メモリの測定は lean.exe を直接 `-M` 付きで走らせ、作業集合を監視して上限で kill する (Python の psutil で 0.25 s ごとに見て `taskkill /T /F`。`-M` が kernel の簡約を止めるかは未確認)。
* `LeanCheckFile` は `#print axioms` をファイル末尾に付け足すので、`namespace ... end` で囲んだ定理は名前が解決できない。修飾名 (`theorem AffineRecurrence.affine_unique`) で宣言する。
* `variable (S : PassSystem _)` の下の再帰定義では、本体の再帰呼び出しに `S.trace` のような field notation が使えない (section 変数は固定引数として既に適用済み): `trace X c k` と書く。
* Mathlib のモジュールを絞って import すると型クラスのインスタンスが見えないことがある (`AddGroup ℤ` は `Mathlib.Algebra.Group.Int.Defs`)。`le_rfl`・`Nat.le_induction` も `Mathlib.Algebra.Group.Basic` だけでは見えないので、`Nat.le_refl`・自前の帰納法で書いた。
* `decide +kernel` が偽を返したときの Lean のエラーは、大きなデータを含む命題の表示で `maximum recursion depth` になることがある。Status は Failed なので判定には影響しない。
* `linear_combination` 証明は定理の仮定に **非退化条件** (`c2 ≠ 0` など) が必要になることが多い。LeanAssist は証明書に使った因子だけを仮定として定理に載せるので、Lean の定理文がそのまま「実際に証明された主張」になる。
* 大きなデータを Lean のリストリテラル (数千要素の `List Nat`) で書くと、`native_decide` 以前に各 `def` のコンパイル (IR 生成) が遅い: V(SSR, 7) の証明書 (2.8 MB) で 607 s・11.8 GB。256 個ずつ 1 つの大きな Nat (16 進リテラル、桁幅はチャンクの最大ビット長) に詰め、Lean 側で `%` と `/` で開く (`TurtleBounded.unpack`; kernel でもコンパイル済みコードでも GMP) と 16 s・0.4 GB、ファイルも 1.8 MB。
* kernel での燃料付き merge sort (`BTree.ofList`) は 3276 件で 17 s かかる (簡約の総量が大きい)。整列は証明書側 (Mathematica) で行い、Lean は計算したキーが狭義単調であることを確かめて一度で平衡木を組む (`treeOfSorted`/`buildBal`、0.8 s)。要素の抜けは探索の失敗になるだけなので安全側。
* 同じファイルの定理は Lean v4.30 の既定では並列に検査される (メモリが足し算になる)。kernel の重い定理を並べるときは `set_option Elab.async false` で 1 つずつにする (メモリは定理ごとに解放される: V(SSR, 7) の 30 定理でピーク 6.8 GB)。
* 構造体インスタンス `{ a := x,` の次の行のフィールドが 1 つ目のフィールドより左にあると `unexpected identifier; expected '}'` になる。生成するデータは 1 行に書く。
* `set_option profiler true` の "type checking took" には、直前のデータ `def` の検査などで約 4 s の基底が乗る (`Nat.blt 0 1` でも 4 s)。小さな計測は差で読む。
* 自分の名前空間に `Quad.wInRange` を定義しても `q.wInRange` (q : `TurtleO1.Quad`) は `TurtleO1.Quad.wInRange` を探して失敗する。`Quad.wInRange q` と明示する。
* 作業集合 (psutil の rss / peak_wset) で上限を見るときは、マシンのメモリが逼迫すると Windows が作業集合を削る (ページング) ので、ピークが実際の必要量より小さく出て時間が延びる (2026-10-16 夜: llama-server.exe が private 28 GiB を持ち空きが 15 GiB のとき、B = 8 の U(1) が 19.1 GiB・409 s で通った。同じ検査は普段 20 GiB を超えて kill)。開始時の空きメモリを記録し、上限より少なければ待つか止める。B = 8 の O1 の `decide +kernel` は単独でも 19.45 GiB (Mathlib 無し、171 s) で、Mathlib のモジュールを import するだけで 20 GiB を超える。

## 8. 2026-12-01 の訂正: 定理 U(1) の周期の節は空虚だった

論文の補足文書 (Lean による検証の解説) を書く過程で、Lean の定理の文を論文の定理 4 と突き合わせたところ、2026-10-16 の `TurtleSound.unbounded` と生成される最終定理に次の問題が見つかった。

1. **周期の節の仮定が満たせない。** 最後の節は「F が単射で、g X の所有菱形に入る*すべての* crossing の上で `next` と一致するなら、入口の軌道は M 以内で繰り返さない」という形だった。モデルでは crossing の型が `Crs = Pt × Pt × ℤ` で命令の番号として任意の整数を許す一方、入る菱形 (`enters`) は番号に依らず、`nextIn` は次の番号を `x.2.2.toNat + 1` (さらに命令列の長さを法とする) として使う。そのため (a, b; −1) と (a, b; −2) は同じ所有菱形に入り、同じ crossing に写る。「すべての crossing で一致」と「単射」は両立せず、節は空虚に真だった。Lean での証明が `TurtleSound.agree_all_unsat` (2 つの仮定から `False`)。
2. **pass の存在が弱い形だった。** 「任意の M に対し、あるレベル m で N(ρ,m) > M かつ pass が存在」としか述べておらず、「根の偶奇の全てのレベルで」は `model_H_all` にあるだけで最終定理の文には出ていなかった。
3. **根の型が文に無かった。** `typ ρ` としか書かれておらず、正の鈍角であることは文面から読めなかった。

訂正 (`CheckerSoundness.lean`、`examples/turtle_port_identities.wl`):

* `TurtleSound.SCross prog x`: 命令の番号が命令列の S の位置である crossing (S 交差)。タートルの一歩は S 交差を S 交差に写す (`nextIn_SCross`、`trace_SCross`)。
* `orbit_eq_trace`・`period_gt` は、F の一致を S 交差の上だけで仮定する形にした (具体的な `turtleSystem` について述べる)。
* `entryIsS c prog pid` (Bool): 入口 port の命令の番号が S の位置であること。検査器 O1〜O6 はこれを確かめていなかった (基底の族の入口 port の番号はどの義務にも現れない)。根ごとに生成ファイルで `decide +kernel` する (`TurtleUnbounded.root_entry_<id>`)。
* `TurtleSound.unbounded`: 根の偶奇の全てのレベル m ≥ B について、長さ N(r,m) > (m − B)/2、入口が S 交差、`Seg`、出口の先が所有されないこと、および S 交差に限った周期の節 (軌道は N(r,m) 回目まで pass に一致し、N(r,m) 以内で繰り返さない)。
* 生成される最終定理: 根の型 (`root_typ_<id>` を `decide +kernel`)、N(m₀)、閉じた漸化式、全てのレベル m₀ + 2s での上の主張。`"Perturb" -> {"Typ", rootId}` を追加。ソースだけを得る `tpUnboundedSource`。

確かめ (2026-12-01、StrixHalo128): cert2_SSSR_1p_1 は `LeanTurtleUnbounded` で Proved (約 110 s、kernel のみ、公理は従来と同じ 5 つ)。22 証明書の結果は `lean/turtle/U1_results.md`。旧版の節が空虚であることは、旧版の生成ファイルに `agree_all_unsat` を付けて Lean で確かめた。

残っていること:

* **訂正後の仮定を満たす F の存在** → 同じ日に Lean の中で示した (§9)。それまでの傍証: 標準超タイル (4 型、レベル 5・7・8) と 4 つの命令列について、所有菱形への S 交差の上で `nextIn` が単射で、像が S 交差であることを Mathematica で確かめた (最大 25,860 個)。
* 教訓: 写像や構造を仮定に取る定理は、仮定を満たす例を具体的なモデルの中で作るか、少なくとも「仮定 ⇒ False」が導けないことを試す。`PassInduction.toy` は抽象構造の仮定の両立しか示さず、具体化で生じたこの矛盾は見えなかった。

## 9. 2026-12-01 (続き): タイル張りのタートルの写像 `turtleMap` — 仮定を満たす F の存在

§8 の訂正の後に残っていた「訂正後の仮定を満たす F の存在」を、`CheckerSoundness.lean` の最後の節 (the turtle of a tiling) で示した。新しい公理は無い。

* **タイル張りの扱い。** タイル張り (またはその一部) を、有向辺が (菱形, 辺) の組として互いに異なる菱形の集合 `EdgeUniqueSet Q` (`Q : Set QuadPt`) として扱う。各菱形は 1 度だけ、`ownedQuads` と同じ書き方 (正の向きの三角形の頂点 A から反時計回り) で入っているものとする。置かれた超タイルの所有菱形はその例 (`edgeUniqueSet_tile`、公理 `TurtleGeom.edgeUnique`)、包含で増えていく超タイルの列の合併もその例 (`edgeUniqueSet_chain`)。
* **一歩の記述。** `stepQ prog q eb x` は、菱形 q に辺 eb から crossing x で入ったタートルの一歩 (`nextIn` は `findEdge` で見つけた菱形での `stepQ`: `nextIn_eq_stepQ`)。`advance_spec`: `advance` の返す crossing は、t 個の R / L の後の最初の S が横切る辺で、向きは `turnSum` だけ回り、命令の番号は (ci + t) mod |P|。`nextS_inj`: S の位置は、その次の S の位置 (巡回) から決まる。
* **`stepQ_inj` (単射性の核)。** Q の菱形に入る 2 つの S 交差 x, y の一歩が同じ crossing なら x = y。証明: 一歩の結果は Q のただ 1 つの菱形のただ 1 つの有向辺 (`EdgeUniqueSet`) なので、菱形と出た辺が一致する。命令の番号から前の S の位置が一致し (`nextS_inj`)、間の R / L と回った量が一致するので、入った辺が一致する。幾何の公理に依らない (`propext`・`Classical.choice`・`Quot.sound` のみ)。
* **`turtleMap prog Q : Crs → Crs`** (noncomputable)。Q の菱形に入る S 交差の上では `stepQ`。それ以外の `Crs` の元 (命令の番号が S の位置でない、または辺の先に Q の菱形が無い。Q の上のタートルはこれらに到達しない) では、命令の番号を命令列の範囲の外へずらす (i ≥ 0 なら i + |P|、i < 0 ならそのまま)。`turtleMap_injective`: `EdgeUniqueSet Q` のもとで `Crs` 全体の上で単射 (幾何の公理なし)。`turtleMap_eq_nextIn` / `turtleMap_eq_next`: Q に含まれる菱形のリスト (置かれた超タイル) の一歩と、その菱形への S 交差の上で一致する (局所性)。
* **`exists_crossing_map`。** どの置かれた超タイル X についても、`unbounded` が F に置く仮定を満たす写像がある (X の所有菱形の `turtleMap`)。最初の版の仮定では存在しなかった (`agree_all_unsat`) ことと対になる。
* **`unbounded_tiling` と、生成される最終定理の最後の節。** g X の所有菱形を含む任意の Q (`EdgeUniqueSet Q`) について、`turtleMap prog Q` のもとで入口の crossing の軌道は N(r, m) 回目まで pass に一致し、N(r, m) 以内で繰り返さない。crossing 写像を仮定に取らない形で、F についての節に `turtleMap prog Q` を代入して得る。

確かめ (2026-12-01、StrixHalo128): 新しい節は 1 回目の検査で通った (誤り・警告なし)。cert2_SSSR_1p_1 は `LeanTurtleUnbounded` で Proved (50.9 s、kernel のみ、最終定理の公理は従来と同じ 5 つ)。22 証明書の結果は `lean/turtle/U1_results.md`。

Lean の外に残ること:

* 実際の Penrose 菱形タイル張り T の菱形の集合が `EdgeUniqueSet` を満たし (菱形が重ならない)、各レベルの超タイルの写し g X の所有菱形を含むこと (古典的事実 (F1)〜(F3))。
* T の上のタートルが、T の辺を横切る S 交差の上で `turtleMap prog Q` と同じ規則で動くこと。これは `stepQ` (= `advance`) の定義と論文のタートルの規則との読み合わせであり、証明すべき命題ではなく定義の対応である。
* 定理 U(2) (hull のコンパクト性による無限周期の軌道の存在) は従来どおり対象外。
