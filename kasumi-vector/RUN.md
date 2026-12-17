# 実行と再現

Apple M4 Max、macOS 27.2.1 で検証した。C++20、Objective-C++、Metal 3.1。XcodeのMetalコンパイラとApple Siliconを使用。FFmpegとffprobe、uv、Python 3.12、NumPy 2.2.6、SciPy 1.18.1を使う。オフライン実行にはuvのローカルキャッシュが必要。測定用スクリプトは同じ名前のファイルを更新するため、再試験は作業コピーで実行する。

## アプリ

Fで全画面、Dで20秒のカメラ移動、スペースで一時停止、左ドラッグで熱源の移動、Bで煙を噴出、右ドラッグで回転、スクロールでズーム、Aで自動運転、Rで初期化。Qは同じ流体の高精度光学に切り替える。このモードは60 fps対象外。⌘Sで8K・16 bit PNGを保存。表示解像度は画面に合わせ上限3840×2160。音楽は動画のみ。

```sh
mkdir -p build measurements ../output
uv run generate_fine.py
make -j3 build/capture build/present
make fluid-check
MTL_DEBUG_LAYER=1 make -j3 release dual-release
```

`generate_fine.py` は全18,432列を順方向の計算と突き合わせた後、3枚の随伴表を生成する。検証機で約18秒。テーブルの読み込みは起動時だけ。対象は高さ128、4段の補間、各段3回の緩和、観測高さ64面に固定。これらや格子境界条件を変える際は `fine_check.py` の転置作用とテーブルを対応させる。元の1方向版の表はCPUで起動時に作る。

## 圧力と実時間

```sh
./probe.sh
./benchmark.sh build/new-timing
```

`probe.sh` は時系列の圧力測定、同一右辺5方式の再生、独立監査を行う。2つのレンダリングの間に1,199回のシミュレーションを進めているので probe のfpsを描画速度と解釈しない。GPU性能は他のGPU処理と重ねず、`benchmark.sh` で測る。旧Liveの実行ファイルが隣にない環境では、元のソルバーを計測機能付きでビルドしたものを用い、実行ファイルのハッシュを残す。測定時には旧ファイルが存在した。画面への提示は[別手順](presentation-method.md)。1回目のシェルで計測器終了後の戻り値保存時にzshの読み取り専用変数に衝突した。CSVと計測器の要約は保存済みで、両試行の提示時刻・シミュレーション時刻・枚数を改めて直接検算した。

## 画像評価

作業コピーの隣に `output/Kasumi-Live.mp4` と `output/Kasumi-Prism.mp4` を置く。これらは既存の比較基準。新しいソース一式に旧映像は同梱しない。WebPは同じ4時刻を可逆で保存する。

```sh
./sweep.sh
./film.sh ../output vector
./film.sh ../output dual
for mode in control dualcontrol norm baseline projection optics lift; do ./film.sh build "$mode"; done
./verify-film.sh ../output/Kasumi-Dual.mp4
cmp build/Kasumi-Dual.bin build/Kasumi-DualControl.bin
cmp build/Kasumi-Vector.bin build/Kasumi-Control.bin
uv run --offline fine_check.py --dual --film
./quality.sh build/metrics
./quality-dual.sh build/metrics-dual
./extract.sh all dual dualcontrol
python3 gallery.py
python3 gallery.py --dual
./triptych.sh
```

比較画面のブラウザー試験はNode.jsとPlaywrightのChromiumを使う。`node check-gallery.cjs ../output/Kasumi-Dual-compare.html build/screens`。外部へのアップロード不要。

主な比較の対応は baseline が従来の圧力＋新しい移流と光学、projection が向きの判定のみ、optics が1方向補正＋新しい移流＋従来の光学、lift が1方向補正だけ、vector が1方向補正＋新しい移流と光学、dual が2方向補正＋新しい移流と光学。圧力のCLI名はそれぞれ `live, vector, lift, lift, lift, dual`。Control、DualControl はそれぞれの最高光学版。

## 丸めの境界事例

初回の監査は方向判定のみの比較方式に1件の違反を検出し、異常終了する。上限を変更せず、別の名前で停止条件を厳しくした方式を再計算する。

```sh
uv run --offline audit_pressure.py --lift --dual --film --out measurements/film-audit.json
build/capture --solver guarded --sparse --detail 0.5 --trace measurements/Kasumi-Guarded-pressure.csv \
  --dump build/Kasumi-Guarded.bin --bench --grid 128 --tracer 160 --quality 7 --fps 60 \
  --frames 2 --interval 1199 --width 3840 --height 2160
uv run --offline audit_pressure.py --lift --dual --film --guarded --out measurements/film-guarded.json
```

上記の監査は全体・粗格子に対応。Dualの細格子条件も含めた判定は必ず `fine_check.py --dual --film` と合わせて読む。実際の煙の濃度や映像の誤差保証にはならない。

## 保存した測定結果

作業ディレクトリには再現用のソース、`measurements/` の集計と時系列、`build/` の実測データがある。最後の照合は `python3 verify_results.py`。測定時のファイル名とハッシュ、表示間隔、各アプリが使うライブラリと表の一致を検査する。ソースZIPには測定ログを含めた。倍精度検算だけを再実行する場合は別の `Kasumi-Dual-pressure.zip` をソースZIPと同じ親フォルダーに展開する。元映像とコンパイル済みアプリは別ファイル。
