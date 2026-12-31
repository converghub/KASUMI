# 第26稿　衝撃波の加熱量は温度計でどこまで決まるか

**同じ圧縮衝撃の実験で、追加測定がなければ最良の最大誤差は約10.22、温度の大小を1回だけ読めば約8.84、温度を正確に読めば約7.46、圧力と温度を正確に読めば6.125です。** この例では $5T-4P$ という一つの測定でも最後の値に達します。係数を変えても同じ精度が出る方向はこの非零倍に限られます。

[英語論文（16ページ）](../../output/pdf/caloric.pdf) · [編集用原稿](../../papers/caloric.typ) · [Lean宣言と各節の対応](claims.tsv) · [監査記録](audit.txt) · [先行研究との比較](prior-art.md) · [出典と照合箇所](priority-sources.tsv)

## 測るのはどの温度か

無次元の物性表から、比体積 $\tau$ と比エントロピー $s$ を引数とする比内部エネルギー $U$ を考えます。圧力は $P=-\partial_\tau U$、温度は $T=\partial_s U$ です。上流を $L$、下流を $R$ とし、**下流の比体積と上流の比エントロピーを組み合わせた比較状態**を $z=(\tau_R,s_L)$ とします。上流から同じ比体積まで等エントロピー圧縮したときの状態です。衝撃波の下流で測った温度だけでは、この状態の温度は分かりません。実験には別途の材料試験や比較経路の較正を想定します。

$$
W=U(z)-U_L,\qquad Q=U_R-U(z),\qquad W+Q=U_R-U_L.
$$

$W$ は単位質量あたりの可逆圧縮仕事、$Q$ は同じ最終比体積での単位質量あたりの衝撃加熱です。衝撃波に対する質量流束 $m=\sqrt{(P_R-P_L)/(\tau_L-\tau_R)}$ を掛ければ、加熱の流束は $mQ$ です。この定義には[固体の衝撃温度測定](https://web.gps.caltech.edu/~asimow/TJA_LindhurstLabWebsite/ListPublications/Papers_pdf/Seismo_1059.pdf#page=2)と[気体の熱化流束](https://arxiv.org/pdf/astro-ph/0305164#page=9)に先例があります。衝撃波内部のどこで熱が生じたか、除荷後に何度になるかを求めるには別の情報が必要です。

論文第5–7節の入力は[この2点](../../../kasumi-cae/examples/thermo-sensor.csv)です。

| 状態 | 比体積 | 比エントロピー | 比内部エネルギー | 圧力 | 温度 |
|---|---:|---:|---:|---:|---:|
| 上流 | 17 | 0 | 0 | 1 | 1 |
| 下流 | 1 | 9 | 64 | 7 | 7 |

このとき $z=(1,0)$、$m=\sqrt{6}/4$、$Q=64-U(z)$ です。全平面で $P,T>0$、滑らかな $U$ が $0\prec D^2U\prec I/t$ を満たすとし、この例では $t=1$ です。誤差とは候補となるすべての物性則に対する $Q$ の絶対誤差の上限です。以下の値は実験対象と単位を変えてそのまま使える普遍定数ではありません。

| 追加測定 | 保証する最小の最大絶対誤差 | 判定・推定の方法 |
|---|---:|---|
| なし | $327/32$ | [開区間](../../proofs/formal/ImpactThresholdCasePlain.lean) $(49/2,719/16)$ の中点を返す |
| $T\le h$ の真偽 | $(19\sqrt{658}-346)/16$ | [一意な閾値](../../proofs/formal/ImpactThermometryCurve.lean)は $h=(30-\sqrt{658})/4$。各分岐の中点を返す |
| 閾値と出力を0.001刻みに制限 | $17673/2000$ | [一意の組](../../proofs/formal/ImpactThermometryGrid.lean)は閾値1.087、以下なら33.336、超えれば36.101 |
| 正確な温度 | $179/24$ | [推定値](../../proofs/formal/ImpactThermometryExact.lean) $563/18+19T/6$。どの最良推定法も $T=7/6$ で[微分係数が19/6](../../proofs/formal/ImpactThermometryRigidity.lean) |
| 正確な圧力と温度 | $49/8$ | [最良のアフィン推定式](../../proofs/formal/ImpactBlockingThermometry.lean) $(85-4P+5T)/2$。[必要な測定方向](../../proofs/formal/ImpactBlockingScalar.lean)も導出 |

上の表は、追加測定の値を知る前の保証です。実際に $(P,T)=(4,1)$ が得られた場合は $31.5<Q<40.5$ に絞り込めるため、条件付きで中点36、誤差4.5を報告できます。

## 物性表を何点残せばよいか

[第3節の判定法](../../proofs/formal/ImpactQuadraticThreshold.lean)は、測定行を両方向の接平面不等式と勾配差の二乗で結びます。成立した条件から実際の滑らかな物性則が作れ、既知の点の近傍で元の物性則を保つこともできます。全平面の曲率上限が必要な場合、観測範囲内だけで上限を検査しても不十分です。[反例](../../proofs/formal/ImpactHessian.lean)では長方形近傍の勾配リプシッツ定数は $124/125$ 以下ですが、同じ長方形の値を保つ凸拡張には、正の比体積の半平面だけでも $265/256$ 以上が必要です。

- **追加測定前の全区間を保つ**場合、圧力・温度の追加下限がなく、曲率上限なしなら[最大4点](../../proofs/formal/ImpactFour.lean)、曲率上限付きなら[最大6点](../../proofs/formal/ImpactSix.lean)です。衝撃波の両端の近傍を別枠で残しても、それぞれ4点と6点を減らせない例があります。
- **測定後の最悪誤差と共通の最適アフィン推定器を保つ**場合、曲率上限を課した適合表で、測定誤差が $k$ 次元の凸集合の線形像なら[最大 $4+k$ 点](../../proofs/formal/ImpactBlockingSummary.lean)です。誤差の範囲を同じ方向に無制限に広げたとき最悪誤差が厳密に増えるなら、最大 $3+k$ 点になります。正確な圧力・温度で[4点](../../proofs/formal/ImpactBlockingFour.lean)、圧力だけで[5点](../../proofs/formal/ImpactBlockingFive.lean)、二つの測定誤差がそれぞれ1/4以内の場合に[6点](../../proofs/formal/ImpactBlockingSix.lean)を要する別々の実験があります。
- **追加下限の矛盾を示す**場合、元の適合表で未観測の $z$ を固定すると最大3点、圧力・温度の下限を一つずつなら満たせる場合は[最大2点](../../proofs/formal/ImpactBlockingSparse.lean)です。上の2点の実験では $P>7$ と $T>2$ はどちらも単独で実現でき、同時には実現できません。

表を見ずに残す点を決められるわけではありません。第11節で示した[期待訪問回数 $37450n$ 以下](../../proofs/formal/ImpactBlockingLinear.lean)は、幅を最適化する二段階の抽出法で $n$ 件の表の行を調べる回数です。小規模最適化・厳密演算・乱数生成の費用を含みません。実際のCAE処理の高速化率を示す値ではありません。

## CAEで追試する

以下はリポジトリ直下から実行します。プロジェクト指定のPython 3.12.14を使い、保存先には未使用ディレクトリを指定します。再実行時は保存先を変えてください。

```sh
cd kasumi-cae
make setup
build/runtime/bin/python -B cae.py thermo --table examples/thermo-double.csv \
  --t 1 --temperature 3 --out build/double
build/runtime/bin/python -B cae.py verify-thermo build/double
PYTHONPATH=. build/runtime/bin/python -B tests/encode_thermo.py
```

[この3点の表](../../../kasumi-cae/examples/thermo-double.csv)は上の2点に $(6,2,72/5,2,2)$ を加えたもので、比較状態に $T>3$ を課しています。厳密な開区間は

$$
\frac{81}{2}-3\sqrt{2}<Q<\frac{781}{20}+\frac{\sqrt{185}}{4}.
$$

- **小数12桁に丸める場合**は、外側の最小閉区間が $[36.257359312880,42.450367627184]$、同じ刻みでの最良推定値は39.353863470032、保証誤差は3.096504157152です。[この例のLean証明](../../proofs/formal/ImpactCaseDouble.lean)は出力値の丸めも検査します。
- 有理数入力でも、最良推定値と誤差を厳密に求めると、単位質量あたりで[代数次数4、流束で8](../../proofs/formal/ImpactDegreeShockExample.lean)になります。[一般の上限](../../proofs/formal/ImpactDegreeShock.lean)にも一致します。
- `--t` を省くと正の比体積の領域での曲率上限なしの問題です。追加下限は厳密不等号で、`--temperature 3` は $T>3$ です。元の2点表で `--t 1 --temperature 4` とすると矛盾を証明して終了コード1を返します。許容解の存在が必要なため、区間幅ゼロの推定値には置き換えられません。
- `thermo` は表と下限からの区間・矛盾判定を実行します。論文の温度計最適設計や任意の凸な誤差集合の最適化を一括実行するオプションはありません。`verify-thermo` は証明書の内容を再計算し、保存した6ファイルと照合します。Leanを起動する処理は次の検査です。

## 機械検査と適用範囲

[研究資料の案内](../../README.md)に従い、Lean 4.19.0と指定のmathlibで、`research/` から実行します。

```sh
python3 -B verify.py caloric
python3 -B check_records.py
```

[15個の入口](roots.txt)の依存先を含め400モジュール、命名した3,122件、生成分を含めた定理5,521件を監査し、カーネル再検査と一致しました。許可公理は `propext`、`Quot.sound`、`Classical.choice` です。対応表は主題に関係する補題を含め250モジュールの1,452宣言を各節へ結び、[生成ツール](../../../kasumi-cae/tests/encode_thermo.py)で8件の事例とLeanソースをバイト単位で比較できます。入出力処理そのものや入力した材料モデルの適切さはLean検証の対象外です。

第13節では、同じ物性則を測る有限個の積分の線形結合を、既に得た返答に合わせて選ぶ場合についても[識別条件](../../proofs/formal/ImpactMeasureHistory.lean)を示しました。また、符号付き数値誤差3項に既知の総和と2つの誤差上限を与え、加熱と圧縮仕事の不確かさも加えた[重み付き和の正確な最悪誤差](../../proofs/formal/ImpactEnvelopeJoint.lean)を求めました。これは与えた集合に対する保証です。任意のソルバーで2つの誤差上限が自動的に求まるわけではありません。

衝撃波の両端の関係と単一の滑らかな材料則を対象としています。一般の三次元固気液連成流、自由界面や相変化、変形固体と渦の動的干渉、5種類の発熱と空間・時間・反復誤差すべての無条件な分離と収束証明は含みません。先行研究を比較した査読前の原稿で、世界初の優先権は未確認です。研究、実装、形式化、執筆にAIを利用しました。
