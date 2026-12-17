# 高解像度版の流体計算

本編には 576 × 384 × 288 セルを採用した。Apple M4 Max で、準備 2.5 秒と本編 20 秒に対応する 2,700 ステップを計算した。映像と同じ熱源軌道で診断専用の計算を行った。46 回の検査で投影後の発散ノルムは投影前の 4.606〜6.670% に収まった。最粗格子の真の相対残差が反復目標 0.001 を超えたのは計算時刻 14.5 秒と 17.5 秒の 2 回で、値は 0.00110932 と 0.00100761 だった。動画中では 12 秒と 15 秒にあたる。

## 高解像度で変更した点

高さ 192、256、384 を追加した。細格子のセル数はそれぞれ 7,962,624、18,874,368、63,700,992。各軸を 2 分の 1 にする操作を最大 5 回行い、最粗格子を 12 × 8 × 6 または 18 × 12 × 9 に収めた。既存の BiCGSTAB の作業領域は 1,944 要素。格子の上限にちょうど対応する。

高さ 192 以上は 60 Hz の映像 1 枚あたり 1/120 秒のステップを 2 回実行する。圧力と右辺の格納には全階層で FP32 を使う。速度、煙濃度、温度、色素の格納は従来どおり FP16。圧力の V サイクルは 2 回、最粗格子の BiCGSTAB は最大 28 反復。

高さ 384 の移動噴流で、最粗格子以外の圧力と右辺を FP16 にした試作版は 0.25 秒時に投影後の発散が 3.84606 倍に増え、検査に失敗した。固定噴流では同じ時刻の検査を通った。圧力と右辺だけ全階層 FP32 に切り替えたところ、同一の移動噴流で 0.25 秒時の比が 0.06201 になり、2 秒までの検査を通った。どの階層の丸めが支配的だったかは未検証。

## 測定

| 高さ | 試験 | 模擬時間 | 検査点 | 投影後の発散比 | 最粗格子の真の相対残差の最大値 |
|---|---|---:|---:|---:|---:|
| 192 | 移動噴流 | 0.50 秒 | 3 | 5.485〜6.106% | 0.000969854 |
| 256 | 移動噴流 | 0.50 秒 | 3 | 5.621〜6.357% | 0.000989115 |
| 384 | 移動噴流 | 2.00 秒 | 9 | 5.233〜6.520% | 0.000991003 |
| 256 | 同じ熱源の軌道 | 22.50 秒 | 46 | 3.863〜6.466% | 0.000993587 |
| 384 | 本編の自動運転 | 22.50 秒 | 46 | 4.606〜6.670% | 0.00110932 |

移動噴流の GPU 時間の中央値は高さ 192、256、384 の順に 7.25、16.98、58.01 ms。単位は 1/120 秒の流体計算 1 ステップ。20 ステップ目から最後までのコマンドバッファ時間を測定し、検査用の読み戻しと描画は除いた。自動運転の検査中は別の描画が並行したため、その時間は性能比較には用いない。

自動運転は最初の 1/60 秒時点と、その後 0.5 秒おきに読み戻した。初期表示に相当する 2.5 秒時に濃度が 0.06 を超えた最上セルの中心は、本編の格子で槽の高さの 85.81%。22.5 秒時の全セル平均濃度は 0.007907168。

発散比は検査時点の最終ステップについて、投影後の発散の L2 ノルムを投影前の値で割ったもの。最粗格子の検査は、最後の V サイクルが返した圧力と平均を引いた右辺を読み戻し、CPU 上の倍精度で離散ラプラシアンと残差を再計算した。全ステップでの収束や実在の煙の物理量、格子収束は保証していない。

高さ 64、96、128 では、従来の 5 試験の各検査行について時間計測列以外の出力値が従来の CSV と一致した。高さ 96 の噴流停止試験では 7.0、8.0、9.5 秒時に真の相対残差が反復目標の 0.001 を超え、最大 0.00112947 だった。停止判定には漸化式の残差を使っており、検査では真の残差の値と発散の減少を別々に記録する。

## 再現手順

このディレクトリで実行する。移動噴流の数値引数は高さと流体ステップ数。最初、30 ステップごと、最後に検査する。

```sh
make build/fluid-test build/fluid.metallib
build/fluid-test build/fluid.metallib 192 60 move
build/fluid-test build/fluid.metallib 256 60 move
build/fluid-test build/fluid.metallib 384 240 move
```

自動運転では `Render.mm` の熱源の更新処理を抽出し、描画を省いた一時実行ファイルに組み込んだ。次のコードで同じ検査ができる。この場合の CSV の step 列は 1/60 秒単位で、各行の末尾で使われた 1/120 秒の流体ステップを検査する。映像を描画する処理や時間測定とは独立している。

```sh
(
set -e
probe="$(mktemp -d)"
cp Render.mm Fluid.hpp fluid-test.mm build/fluid.metallib "$probe/"
cd "$probe"
python3 - <<'PY'
from pathlib import Path
f=Path('fluid-test.mm').read_text()
s=Path('Render.mm').read_text()
prologue=s[s.index('float smooth('):s.index('\n}\n\nstruct Scene::State')]
evolve=s[s.index('    void evolve('):s.index('    Uniform params(')]
insert=prologue+"""
struct Scene {bool automatic=true; float x=0,z=0,heat=1;};
struct Trajectory {
    Fluid& fluid;
    int substeps;
    long long tick=0;
    double carry=0;
    float injection=0, sx=0,sz=0, strength=1,autoSpin=0;
    bool clear=true;
"""+evolve+"};\n"
f=f.replace('int test(',insert+'int test(')
f=f.replace('const int hz=60*stepsPerFrame;', 'const int hz=60; Scene a; Trajectory trajectory{fluid,stepsPerFrame};')
f=f[:f.index('        if(i==1)fluid.reset(cb);')]+'''        trajectory.evolve(a,cb,1);
        const bool inspect=i==1 || i%30==0 || i==count;
'''+f[f.index('        [cb commit]'):]
f=f.replace('snapshot(vol,file,method=="zero",heat>0.f||puff>0.f);', 'snapshot(vol,file,false,true);')
f=f.replace('std::string method=argc>4?argv[4]:"still";', 'std::string method="move";')
f=f.replace('ms GPU per step', 'ms GPU per 1/60 s tick (2 substeps)')
Path('auto.mm').write_text(f)
PY
xcrun -sdk macosx clang++ -std=c++20 -O3 -mmacosx-version-min=14.0 \
  -ffp-contract=off -fobjc-arc -Wall -Wextra -Werror auto.mm \
  -framework Metal -framework Foundation -o auto
./auto ./fluid.metallib 384 1350 > 384-movie.csv
./auto ./fluid.metallib 256 1350 > 256-movie.csv
echo "$probe"
)
```
