# 同一の圧力問題を5方式で解く

Live で保存した 1,349 ステップ × 2 V サイクルを使う。各方式の流れを最初から発展させた場合、前の解が異なると次の右辺も変わる。この試験では各回の右辺と熱源座標を固定し、ゼロ初期値から粗格子だけを再計算する。

## 再実行

macOS と Metal 対応の Xcode、Python 3 が必要。計測中は他の GPU ジョブを避ける。作業用コピーで次を実行する。

```sh
./replay.sh
uv run --offline audit_pressure.py --lift --dual --prefix measurements/replay- --raw-prefix replay- --require-same-rhs --out measurements/replay-audit.json
uv run --offline fine_check.py --dual
```

2 行目は全体と粗格子の向き、3 行目は細格子にも及ぶ倍精度の再検算。uv の依存キャッシュが空の場合は通常の uv run を使う。最初の行は build/live.bin と measurements/probe-live.csv を読む。どちらかが無ければ build/replay-input.{bin,csv} に同じ設定の Live を再計算する。測定出力は measurements/replay-* と build/replay-*.bin。再実行で同名の測定を置き換える。

## 入力と判定

- 各回で 12 × 8 × 6 の RG32Float テクスチャを使う。保存済みの圧力をゼロで消し、右辺だけを復元する。全方式が同じ flowCoarseBiCGSTAB を使う。熱源座標は同一の CSV から渡す。
- 元のダンプは Neumann の定数モードを除去済みで、カーネルで再度平均を引く。M4 Max での試験では元の右辺と 2,399 件がビット単位で異なった。再生した5方式間では 2,698 件すべての補正後の右辺がビット一致した。元の Live の採否や反復数を調べるには元の軌跡のログを使う。
- 各方式で全件を1周し、圧力と右辺を保存する。その後はダンプを切り、5ラウンドで各方式が各順位に1回ずつ現れる順を使用する。直前の方式は均衡させていない。毎回、判定や反復数を含む52バイトの全診断レコードが最初の1周と完全に一致することを検査する。
- M4 Max での同一右辺試験では live、norm、vector、lift、dual の順に BiCGSTAB が 52,296、83,857、62,255、53,409、52,296 反復、追加 CG が 0、20、2、0、0 反復。各方式固有の基準超過はゼロ。Live の 2,288 件は追加の射影条件を超えた。lift で採用された補正は 2,695 件、dual は 2,698 件。

## 計測範囲

replay-times.csv は1行が全 2,698 問。最大64問ごとにコマンドバッファを作り、各問題に1スレッドグループ512スレッドを順に送る。cpu_upload_ms は入力転送とログ初期化、cpu_encode_commit_ms はエンコードと送信、gpu_ms は各バッファの GPUEndTime と GPUStartTime の差の和、wall_ms は完了待ちとログ読み取りを含む経過時間。各時間は一部が重なる。replay-summary.json は5回の中央値、最大残差、入力ハッシュなどを収録する。GPU の他の処理で経過時間は変動する。移流・光学・画面表示はこの測定に含まれない。
