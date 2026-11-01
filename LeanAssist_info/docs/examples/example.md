# LeanAssist 使用例集

## 1. 環境の確認

```mathematica
Needs["LeanAssist`"];
LeanAssistStatus[]
```

出力例：Lean ツールチェーン・Mathlib プロジェクト・LeanLink の状態を示す Dataset が表示されます。

## 2. Lean ソースのコンパイルと検査

```mathematica
src = "theorem add_zero' (n : Nat) : n + 0 = n := by simp";
res = LeanCheck[src];
res["Status"]
```

出力例：`"Proved"`

## 3. 診断メッセージと sorry の検出

```mathematica
res = LeanCheck["theorem t (a b : Nat) : a + b = b + a := by sorry"];
{res["Status"], LeanDiagnostics[res]}
```

出力例：Status は `"Sorry"` となり、警告が Dataset に列挙されます。

## 4. Wolfram 式から Lean 定理を生成

```mathematica
thm = LeanTheorem["sq_nonneg'", {x}, {}, x^2 >= 0, "Proof" -> "positivity"];
LeanSource[thm]
```

出力例：`import Mathlib` から始まる `theorem sq_nonneg' (x : ℝ) : x ^ 2 ≥ 0 := by positivity` を含むソース文字列。

## 5. 多項式恒等式の証明書（Groebner 基底）

```mathematica
thm = LeanPolynomialTheorem["id1", {x, y}, {x + y == 1, x - y == 0}, 2 x == 1];
res = LeanProve[thm];
{thm["Certificates"][[1]]["Found"], res["Status"]}
```

出力例：`{True, "Proved"}`

## 6. 幾何定理の自動証明

```mathematica
scene = GeometricScene[{"A", "B", "C", "M"}, {Triangle[{"A", "B", "C"}], M == Midpoint[{"A", "B"}]}];
thm = LeanGeometryTheorem[scene, EuclideanDistance["A", "M"] == EuclideanDistance["M", "B"]];
LeanProve[thm]["Status"]
```

出力例：`"Proved"`

## 7. グラフの性質を decide で検証

```mathematica
g = CycleGraph[6];
thm = LeanGraphTheorem[g, "Bipartite"];
{thm["Claim"], LeanProve[thm]["Status"]}
```

出力例：二部グラフであるという主張文と `"Proved"` が返ります。

## 8. 論理式の判定と証明

```mathematica
thm = LeanLogicTheorem[Implies[p && q, p]];
{thm["Kind"], thm["Verdict"], LeanProve[thm]["Status"]}
```

出力例：`{"Propositional", "Tautology", "Proved"}`

## 9. 証明過程の可視化

```mathematica
thm = LeanPolynomialTheorem["id2", {x, y}, {x == y}, x^2 == y^2];
LeanProofView[thm]
```

出力例：Goals・Tactics・Cancellation などのタブを持つ証明過程ビューが表示されます。