# KASUMI 乱択読み取り下限の Lean 証明

1024 × 1024 の閉格子で期待絶対誤差を半減するには、少なくとも **3,726 セル** の読み取りが必要です。正確な最小値は未確定です。

- [主要定理](formal/DriftConclusion.lean)の `risk_1024` は、3,725 回で誤差 512.02 を全許容入力に保証できないことを述べます。`lower_1024` が 3,726 という下限を導きます。
- [日本語の証明ノート](scratch/lift1024/Proof.md)に、モデル、改良点、数値の意味、先行研究と検証手順をまとめました。
- [旧定理](formal/DeepFloorConclusion.lean)も収録しています。新旧の下限に必要な 238 モジュールが検証対象です。
- [監査記録](results/audit.txt)、[再検査記録](results/replay.log)、[定理の型](results/types.txt)、[独立な分数計算](scratch/lift1024/verified.log)を同梱しています。

## 手元での再検証

この README がある `research/random-half` で実行します。ファイルの照合と数値の検算には Python 3.9 以降の標準ライブラリと Bash を使います。

```sh
python3 -B check_files.py
bash check_numbers.sh
```

Lean の再検証には Lean 4.19.0 と同梱のマニフェストが指定する mathlib が必要です。依存パッケージの準備にはネットワークを使用します。準備済みなら最初の行は省略できます。

```sh
lake exe cache get
FLUX_JOBS=4 bash verify.sh new-results
```

`new-results` には未使用のパスを指定します。検証器は、ローカルモジュールを空のビルド先でコンパイルし、Lean のカーネルで再検査します。Lean 本体と上流パッケージは信頼の前提です。付属の監査記録はこの計算に使った部分の記録です。別の上限定理や外部文献の正しさ、学術上の優先権は検証対象に含まれません。

## 追加の対照実験

[Control.lean](scratch/lift1024/Control.lean) は旧一律値を使った場合と、中央値の補正を省いた場合の整数比較を検査します。主定理の依存先 238 モジュールとは別に検査したファイルです。[実行記録](scratch/lift1024/control.log)を同梱しています。再検査に含めるには、このディレクトリの別コピーで次を実行します。

```sh
cp scratch/lift1024/Control.lean formal/Control.lean
FLUX_JOBS=4 bash verify.sh with-controls
```
