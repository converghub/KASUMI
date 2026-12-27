# 15　どの物体が格子面をふさぐか

規則配置した物体の中に点が含まれるかを、一つの候補だけで決める条件を [論文](../../output/pdf/folded-wall.pdf) にまとめた。[実装と操作](../../../kasumi-vector/OBJECTS.md) には任意モデルの読込手順もある。

軸ごとに、物体の半幅とアドレス計算の誤差上限の和が配置間隔の半分より小さければ、丸めて配列の範囲に制限した添字だけを調べてよい。等号で破れる例と、選ばなかった物体までの距離下限も証明した。複製のない軸にはこの制限を課さない。判定に使う形状や符号の丸め誤差まで含めるには別の証明が要る。

## 再現

リポジトリのルートから実行する。Metal を含む Xcode と Apple Silicon の Mac を使う。Lean は [研究索引](../../README.md) の手順で準備する。

```sh
cd research
python3 -B verify.py folded-wall
cd ../kasumi-vector
make objects-check
make array-benchmark
for group in pack bed vanes mirror fork; do
    build/check-walls "$group" 128 160 300
done
for group in sphere side partition zero; do
    build/check-walls "$group" 128 160 240
done
```

- [機械検証記録](audit.txt) と [定理対応表](claims.tsv) は実数・整数上の主張に対応する。形状の反復自体には先行例がある。優先権の主張はしない。
- [構築時間](array.csv) は M4 Max の GPU 上で計測した。中心を事前計算した全件走査と、実際のアプリの一括配置を比較する。順序を交替し、短い方だけ50回をまとめて割った。27,648個の生成で比の中央値は約1,150倍。空間索引や他研究室のコードとの比較、流体計算全体の高速化率には使えない。
- [密配置](pack.csv) は 192×128×96 の全セルで整数式と一致し、独立した連結成分を27,648個確認した。圧力格子の球体積は滑らかな球より約30.4%小さい。この粗さで実物の抗力精度を主張できない。[疎配置](bed.csv) は288個。
- [球](sphere.csv) と [移動後](side.csv) の煙の広がり、[仕切り](partition.csv) 上の漏れ、[無加熱](zero.csv)、[分岐](fork.csv)、[羽根](vanes.csv) と [反転](mirror.csv) の回転指標を収録した。240ステップの先行記録には後で追加した `spin_y` と `band_dye` の列がない。`gpu_ms` は各記録時の更新1回の GPU 時間で、読戻しや描画を含まない。
- 固定した壁を扱う。自由運動する多体と気液の双方向連成は別の実験である。
