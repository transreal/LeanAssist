# LeanAssist インストール手順書

Lean 4 による定理証明を Wolfram Language から支援するパッケージです。macOS/Linux ではパス区切りやシェルコマンドを適宜読み替えてください

## 1. 動作環境

| 項目 | 要件 |
|------|------|
| OS | Windows 11（WSL2 不要） |
| Mathematica | 13.x 以降（幾何機能は `GeometricScene` / `FindGeometricConjectures` を使用するため最新版を推奨） |
| Lean 4 | elan 経由でインストールしたツールチェーン |
| Mathlib | 既存の Lake プロジェクトでビルド済み（Mathlib を使う場合） |
| Wolfram/LeanLink | 任意（`LeanLinkImport` および goal 状態の表示用） |

## 2. 外部ツールのインストール

### 2.1 elan（Lean 4 ツールチェーン管理）

PowerShell で次を実行します。

```powershell
winget install --id leanprover.elan -e
# または公式インストーラ (elan-init.exe) を使用
```

インストール後、新しいターミナルで確認します。

```powershell
elan --version
lean --version
lake --version
```

ツールチェーンは既定で `%USERPROFILE%\.elan` に配置されます。環境変数 `ELAN_HOME` を設定している場合はそちらが使われます。

### 2.2 ツールチェーンの用意

LeanAssist は Mathlib を使わないソースを、Wolfram/LeanLink パクレットの `lean-toolchain`（既定は `leanprover/lean4:v4.30.0`）でコンパイルします。該当ツールチェーンを導入しておきます。

```powershell
elan toolchain install leanprover/lean4:v4.30.0
```

### 2.3 Mathlib プロジェクト（任意）

`import Mathlib` を含むソースを検査するには、Mathlib をビルド済みの Lake プロジェクトが必要です。既定の場所は `~/src/mathlib4`（`%USERPROFILE%\src\mathlib4`）です。

```powershell
mkdir $env:USERPROFILE\src
cd $env:USERPROFILE\src
git clone https://github.com/leanprover-community/mathlib4.git
cd mathlib4
lake exe cache get
```

`lake exe cache get` でビルド済みキャッシュを取得すると、フルビルドを避けられます。

### 2.4 Wolfram/LeanLink（任意）

`LeanLinkImport` を使う場合のみ、Wolfram/LeanLink パクレットを導入してください。未導入でも他の機能は動作します。

## 3. パッケージの配置

1. [LeanAssist](https://github.com/transreal/LeanAssist) から `LeanAssist.wl` を取得します。
2. `LeanAssist.wl` を `$packageDirectory` に**直接**置きます（サブフォルダは不可）。
3. 付属フォルダ `LeanAssist_info`（`lean/` テンプレート、docs、examples）も同じ `$packageDirectory` 直下に置きます。グラフ定理（`LeanGraphTheorem`）は `LeanAssist_info/lean/graph/FinGraph_template.lean` を使用します。

```
$packageDirectory/
├─ LeanAssist.wl
└─ LeanAssist_info/
   └─ lean/graph/FinGraph_template.lean
```

## 4. $Path の設定

`$Path` には `$packageDirectory` 自体を追加します（パッケージ個別のサブディレクトリは追加しません）。

```mathematica
If[!MemberQ[$Path, $packageDirectory], AppendTo[$Path, $packageDirectory]];
```

claudecode を使用している場合、`$Path` は自動的に設定されます。

## 5. パッケージの読み込み

開発環境は UTF-8 を前提とします。

```mathematica
Block[{$CharacterEncoding = "UTF-8"},
  Needs["LeanAssist`", "LeanAssist.wl"]];
```

`$packageDirectory` が `$Path` 上にあるため、ファイル名のみの指定で読み込めます。

## 6. 設定変数

| 変数 | 既定値 | 説明 |
|------|--------|------|
| `$LeanAssistMathlibDirectory` | `~/src/mathlib4`（存在しなければ `None`） | Mathlib をビルド済みの Lake プロジェクト |
| `$LeanAssistToolchain` | `Automatic` | elan のツールチェーン名（LeanLink → Mathlib → v4.30.0 の順に決定） |
| `$LeanAssistTimeout` | `600` | 1 回のコンパイルの制限時間（秒） |
| `$LeanAssistWorkDirectory` | `$TemporaryDirectory/LeanAssist` | 生成 `.lean` ファイルと出力の保存先 |
| `$LeanAssistDirectory` | `<パッケージ場所>/LeanAssist_info` | テンプレート・docs の場所 |

Mathlib を別の場所に置いた場合や、ツールチェーンを固定したい場合の最小例です。

```mathematica
$LeanAssistMathlibDirectory = "C:\\Users\\<ユーザー名>\\src\\mathlib4";
$LeanAssistToolchain = "leanprover/lean4:v4.30.0";
$LeanAssistTimeout = 900;
```

注意：生成ファイルの出力先（`"Directory"`）は `$TemporaryDirectory` 配下に限られます。それ以外を指定すると警告のうえ既定値に戻されます。

## 7. API キーの設定

LeanAssist 自体は外部 LLM の API キーを必要としません。キーの設定は不要です。

## 8. 動作確認

### 8.1 環境の確認

```mathematica
LeanAssistStatus[]
LeanToolchainBinary["lean"]
LeanToolchainBinary["lake"]
```

`LeanAssistStatus[]` の Dataset でツールチェーン、Mathlib プロジェクト、LeanLink の検出状況を確認できます。

### 8.2 Lean ソースの検査（Mathlib 不要）

```mathematica
LeanCheck["theorem two_add_two : 2 + 2 = 4 := by decide"]
```

`Status` が `"Proved"` なら成功です。

### 8.3 定理オブジェクトによる検査（Mathlib 使用）

```mathematica
thm = LeanTheorem["sq_nonneg_ex", {x}, {}, x^2 >= 0, "Proof" -> "positivity"];
LeanProve[thm]
```

### 8.4 多項式恒等式の証明（Mathlib 使用）

```mathematica
LeanProve @ LeanPolynomialTheorem["sq_expand", {a, b}, {},
  (a + b)^2 == a^2 + 2 a b + b^2]
```

## 9. トラブルシューティング

| 症状 | 対処 |
|------|------|
| `Status` が `"Error"` | `LeanToolchainBinary["lean"]` のパスが存在するか確認し、`elan toolchain list` と照合します。 |
| Mathlib の import に失敗 | `$LeanAssistMathlibDirectory` が正しいか、`lake exe cache get` を実行済みか確認します。 |
| `"Timeout"` | `"Timeout" -> 1200` を指定するか `$LeanAssistTimeout` を増やします。 |
| `"Rejected"` | `LeanSourceGuard` が `#eval` や許可外 import などを拒否しています。`LeanSourceGuard[src]` で該当箇所を確認します。 |
| 文字化け | `Block[{$CharacterEncoding = "UTF-8"}, ...]` で読み込んでいるか確認します。 |

## 10. 関連パッケージ

- claudecode: https://github.com/transreal/claudecode（`$Path` 自動設定に利用）