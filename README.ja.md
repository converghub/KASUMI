# KASUMI · 霞

[English](README.md) · [煙と圧力補正](kasumi-vector/README.md) · [水滴の衝突](kasumi-crown/README.md) · [着水前の空気膜](kasumi-crown-air/README.md) · [研究論文とLean証明](research/README.md)

ガラス槽の底で熱源を動かすと、先に放出した煙と新しい噴流の間に渦が生まれます。水滴のデモでは、着水直前の空気の扱いを変えながら、薄い水膜から王冠が立ち上がる様子をコマ送りで観察できます。

![Prismで描画したガラス槽と琥珀色の熱源から立ち上る青い煙](docs/prism.jpg)

*煙の画質比較の基準に使った Prism の描画例です。*

## 物体を置いて試す

このブランチを取得したら `make objects`、続いて `open output/Kasumi-Objects.app` を実行します。熱源の上にV字の整流板と球が現れます。**O** で物体パネルを開閉し、ドラッグで物体を移動できます。OBJ・STLをウィンドウに落とすと、その形を煙の計算に取り込みます。

![固定物体の配置画面。中央の隙間を抜けた煙が球を回り込む](docs/objects.jpg)

「実験を選ぶ」から球を27,648個並べた配置も選べます。物体は固定壁で、配置を編集したときに格子を作り直します。[動かし方・ファイルの仕様・検証と制限](kasumi-vector/OBJECTS.md) も参照してください。

## 煙を動かす

Apple Silicon 搭載の Mac、macOS 14 以降、Metal コンパイラを含む Xcode を使います。`xcrun -sdk macosx -find metal` でコンパイラを確認できます。Dual は uv と Python 3.12 を使い、初回に必要なパッケージを取得して約 85 MB の随伴表を生成します。アプリはローカルで署名します。

```sh
git clone --branch research/heat-recovery https://github.com/converghub/KASUMI.git
cd KASUMI
make dual
open output/Kasumi-Dual.app
```

**D** で20秒のカメラ移動が始まります。左ドラッグで熱源を動かし、**B** で煙を出してから **スペース** で止めます。右ドラッグで視点を回すと、渦の重なりが見えます。**Q** で光学計算の精度を切り替え、**⌘S** で8K静止画を保存できます。

残差ノルムが同じくらいでも、圧力誤差が噴流に与える影響は方向によって変わります。Dual は事前に求めた2方向を使って、熱源の真上の流れに効く誤差を補正します。[同じ右辺での比較](kasumi-vector/replay.md)に精度と追加の計算時間を記録しています。

## 水滴の衝突をコマ送りで見る

![Crownで描画した水の王冠と飛沫](docs/crown.jpg)

*Crown で突起と飛沫の演出を有効にした例です。A で演出を外して、軸対称計算から得た回転面を確認できます。*

水滴のデモでは、コマンドラインから使える FFmpeg と Metal レイトレーシング対応の GPU も必要です。

```sh
make crown-air
open kasumi-crown-air/build/Kasumi-Crown-Air.app
```

**スペース** で一時停止、**右矢印** で1コマ進みます。**G** で圧縮性空気、密度一定、気体荷重なしを切り替え、**1・2・3** で水膜の厚さを選びます。空気膜の縮約モデルが推定するのは接触前の圧力です。突起と飛沫は描画上の演出で、液体の計算には戻しません。実験との定量的な照合は今後の課題です。

## 7種類のアプリ

| ビルド | 内容 | 生成先 |
| --- | --- | --- |
| `make chamber` | [初代の煙の実験槽](kasumi/README.md) | `output/Kasumi.app` |
| `make prism` | [高精度の光学計算と静止画](kasumi-prism/README.md) | `output/Kasumi-Prism.app` |
| `make live` | [実時間描画と画面への提示間隔](kasumi-live/README.md) | `output/Kasumi-Live.app` |
| `make vector` | [1方向の圧力補正](kasumi-vector/pressure-audit.md) | `output/Kasumi-Vector.app` |
| `make objects` | [固定物体と煙](kasumi-vector/OBJECTS.md) | `output/Kasumi-Objects.app` |
| `make dual` | [2方向の圧力補正](kasumi-vector/README.md) | `output/Kasumi-Dual.app` |
| `make crown` | [水滴と水膜の衝突](kasumi-crown/README.md) | `kasumi-crown/build/Kasumi-Crown.app` |
| `make crown-air` | [圧縮性空気と液面の応答](kasumi-crown-air/README.md) | `kasumi-crown-air/build/Kasumi-Crown-Air.app` |

## 検証する

```sh
make verify-data               # 保存した水滴・空気膜の数値を検算し、HTMLを生成
MTL_DEBUG_LAYER=1 make check   # Macのデスクトップ環境で全アプリの動作を検査
make fluid-check               # 煙の流体計算とトレーサーのテスト
```

保存データの検算は Python 3 と Make だけで実行できます。生成した `kasumi-crown-air/build/Kasumi-Crown-Air.html` をブラウザーで開くと、空気膜の4条件を比較できます。

掲載した測定値は Apple M4 Max で取得しました。4K・60 fps で書き出した映像と、実際に画面へ提示できたフレームの記録は分けています。[画面提示の測定](kasumi-vector/presentation-method.md)と[画質比較](kasumi-vector/quality-method.md)で測定条件や取りこぼしを確認できます。

各実験の解説に登場するアプリ、動画、生の流体場、生成済みの随伴表は公開ソースに含みません。Vector と Dual の全項目を照合する場合は、[実行と再現](kasumi-vector/RUN.md)の手順で必要なデータを生成します。計測用スクリプトの一部は同名の測定結果を更新するので、再計測には別の作業コピーを使ってください。
