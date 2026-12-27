# KASUMI CAE

流路に置いた物体の抗力を求め、格子を変えたときの差と、同じ格子で圧力を解き直したときに動き得る量を調べる。後者の一部には参照解を使わない上限がある。配管、伝熱、水槽、衝撃波についても、量ごとに根拠と限界を表示する。

![円柱を過ぎる流れ。上に流速と流線、下に抗力係数、揚力係数、圧力差と検査ごとの判定](docs/window.png)

## 最初の計算

Apple Silicon 搭載の Mac、macOS 14 以降、Metal コンパイラを含む Xcode、uv を使う。リポジトリ直下で実行する。初回は Python 3.12.14 と[依存パッケージ](requirements.txt)を取得する。ビルドはローカル署名で、アプリはこの作業ツリー内の計算コードと仮想環境を参照する。単体で移動させることはできない。

```sh
xcrun -sdk macosx -find metal
make cae
open output/Kasumi-CAE.app
```

1. 「流体力」の「円柱の基準試験 · Re 20」を開き、「この条件で計算」を押す。高さ 0.41 m の流路に直径 0.1 m の円柱を置き、入口の平均速度を 0.2 m/s とする。例題名の Re 20 は円柱直径が基準で、物理量一覧の Re 164 は流路の水力直径 0.82 m が基準。計算中は入力条件と進捗を確認できる。
2. 結果の「検査」で抗力係数・揚力係数・前後の圧力差を[DFG の基準値](https://wwwold.mathematik.tu-dortmund.de/~featflow/en/benchmarks/cfdbenchmarking/flow/dfg_benchmark1_re20.html)と比べる。「誤差保証」では圧力補正に由来する分だけを調べる。格子・境界・モデルを変更しても同じ保証が使えるかは、各量の定義による。
3. 「格子を3段階で比較」を選び、同じ形状・流体条件で量ごとの変化を見る。途中で計算規模の上限に達した場合は分割数や局所細分を下げる。格子間の差は連続解までの誤差上限にはならない。
4. 「履歴」から以前の計算を開ける。「結果一式」から入力、指標・検査の CSV、場の配列、計算記録を保存できる。形状ファイルも含むため、配布前には中身を確認する。

計算は端末内で実行する。通常の保存先は `~/Library/Application Support/KASUMI CAE/Runs`。`make -C kasumi-cae run` ではローカルサーバーをブラウザーで開き、`kasumi-cae/build/runs` に保存する。アプリを閉じた後も保存データが残る。

## 自分の物体を置く

「流体力」の「断面の読込み」または「立体の読込み」を選ぶ。まず [lens.csv](examples/lens.csv) か [bevel.obj](examples/bevel.obj) で試せる。ファイルの座標は比率として使う。**回転前の外接箱の最長辺**を `size` でメートル指定し、中心・角度・三次元では奥行方向の位置と傾きも設定する。入口や壁に接しないように置く。角のある物体では表面と稜線の分割を独立に変更できる。

| 形式 | 読み込める範囲 |
|---|---|
| CSV / TXT / DAT | 外周順の x, y 二列、3〜500 点、128 KiB まで。最初の点を最後に再掲可。自己交差・穴・複数輪郭は対象外 |
| STEP / STP | 外部参照や密閉した空洞を含まない一つのソリッド、5,000 面以下、24 MiB まで |
| STL / OBJ | 単一の閉じた立体。向きのそろった三角形 4〜3,000 枚、24 MiB まで |

細い隙間、薄い形状、微小な辺は格子生成に失敗する場合がある。CAD アセンブリ、可動部品の接触や任意の乱流外部流はこの計算の対象外である。

## 結果をどう使うか

| 解析 | モデルと主な量 | 確かめること |
|---|---|---|
| 流体力 `aero` | 二・三次元、定常・非圧縮の層流。圧力と粘性による力、係数、圧力差 | 弱形式の反力と表面応力の積分の差、[逆流](docs/outlet.md)、[補正量の丸め](docs/moment-check.md) |
| 配管 `pipe` | 円管、平行平板、正方形ダクト、同心二重管。圧力損失と水動力 | 発達した層流の理論値との差、流量の保存。ポンプ効率は含めない |
| 伝熱 `thermal` | 定常速度場を使った移流拡散。加熱壁、熱流束、粘性発熱 | 熱収支、二次要素内の極値、既知の分布との差。温度による流れの変化は扱わない |
| 自由水面 `water` | KASUMI Transport による三次元の密閉水槽と漂流体。水位、右壁荷重・作用高さ | [圧力補正とセル内の液体配置の不確かさ](docs/water.md)、静水・定在波・水柱崩壊との比較 |
| 衝撃波 `shock` | 理想気体。くさび、衝撃波管、渦との干渉。圧力、荷重、等エントロピー圧縮からの超過 | [対照計算と格子依存性](docs/shock.md)。渦の熱量差は細分で符号が変わり、増減の判定を保留 |

流体力・配管・伝熱の流れには二次速度・一次圧力要素を使う。線形系の自動選択では二次元に連立直接法、三次元に圧力 Schur 補行列の GMRES を使う。二次元は GMRES にも切り替えられる。三次元はメモリ使用量を抑えるため連立直接法を選べない。保存した面流量と、二次要素を厳密に積分した面流量を区別し、重み付き射影と反力への寄与を再検査する。[第19稿](../research/records/force-write/README.md)の例では、流量の誤差を小さくしても抗力の対流項が正しい丸めから外れる。

各モデルの全検査を通った場合も、保証は表示された量と仮定に限る。全マッハ数の固気液連成問題を一つの系として解く機能、格子や物性を含む総誤差の一括保証、実機での設計認証には達していない。[検証データと未達条件](evidence/README.md)を参照。

## コマンドで再現する

以下は `kasumi-cae` 内で実行する。`--out` は新規ディレクトリ。`--preset` は 0 始まりで、`models` から入力項目、単位、範囲、例題を取得できる。

```sh
make all
P=build/runtime/bin/python
"$P" cae.py models > build/models.json
"$P" cae.py run aero --preset 0 --out build/cylinder
"$P" cae.py verify build/cylinder
"$P" -m solvers.outlet_projection build/cylinder
"$P" cae.py run --case build/cylinder --set levels=2 --out build/fine
"$P" cae.py run aero --preset 4 --geometry examples/lens.csv --out build/lens
"$P" cae.py run aero --preset 5 --geometry examples/bevel.obj \
  --set surface_refine=1.5 --set edge_refine=3 --out build/bevel
```

`run` は全検査を通ると 0、結果を保存して未達があると 1、入力不備や計算失敗では 2 を返す。`verify` は `receipt.json` に記録したハッシュ、検査の集計、場の軸を確認する。定常流では二種類の射影を整数で再検査し、反力への寄与、伝熱では要素内の温度範囲も照合する。`same_sources` は手元のソースとの一致を別に示す。記録一式の真正性や PDE の再計算を保証する仕組みではない。

保存した定常流から `python -m solvers.outlet_projection` を実行すると、出口の逆流量が圧力補正を解き切ることでどれだけ変わり得るかを検査できる。`installed` が適用した場、`projected` が同じ節点と重みを使う厳密な離散射影の区間。両者とも入口断面積で規格化する前の無次元流量である。[第20稿](../research/records/simplex/README.md)に条件、式、照合結果を収録した。

- `make check` で保存データ、Lean 入力の再生成、独立検算、回帰試験を実行する。
- `make -k studies` で工学的な目標を調べる。未達の例を含むため、今回の一括実行は非ゼロ終了する。
- `make check-shock-lean MATHLIB_PROJECT=/absolute/path/to/project` で [衝撃波の研究ノート](docs/shock.md)の Lean 部分を検査する。ほかの証明は [research](../research/README.md) から再生する。
- ブラウザーの操作試験には別途 Playwright と Chromium が必要。`python3 tests/ui.py build/ui-check` を使う。
