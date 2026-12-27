# 回転楕円体の同時接触と運動エネルギー収支

[丸山・青木・牛島（2014）](https://doi.org/10.2208/jscejam.70.I_185)は自由表面流中の多数の物体を対象に、動的負荷分散を調べた。本稿では物体の形状を一様密度の回転楕円体に限定し、単一 GPU で物体間と箱壁の接触を計算する。目的は密集時にも接触数の打ち切りを避け、同時衝突に特有の数値散逸を二体の反発・摩擦から分けて測ることである。以下の単体試験には流体更新を含めない。元論文の連成計算との速度比や手法の優先権は主張しない。

## 1　入力と空間探索

`Grain` は重心位置 $x$、速度 $u$、対称軸 $n$ と質量あたりの世界座標系の角運動量 $\ell$ を持つ。赤道半径 $a$、極半径 $c$、密度 $\rho$ から

$$
m=\frac{4\pi}{3}a^2c\rho,\qquad
I/m=\frac{a^2+c^2}{5}(I_3-nn^\top)+\frac{2a^2}{5}nn^\top
$$

を使う。軸ベクトルは許容範囲内で再正規化する。入力済みの外力は重ねて加えない。

- `ContactParams.bins` は箱を覆うビン数と粒子数、`box` は各辺長と時間刻みである。`law` はビンの幅 $h$、動摩擦係数 $\mu$、反発係数 $e$、貫入補正係数 $\beta$ の順とする。標準の検査値は $(0.10,0.20,0.05,0.18)$ である。単位は m、kg、s。
- $0.6\le c/a\le1.5$ と $2\max(a,c)\le h$ を想定する。接触中の二体の重心間距離は常に幅以下なので、同じビンと隣接する計 27 ビンで十分である。除算によるビン番号を積和演算で境界照合する。複数のスレッドが挿入した後、ビン内の連結リストを粒子番号でマージソートして加算順を決める。
- 1 回目の探索で各粒子の実接触数を決める。先頭 7 件を再利用し、8 件以上なら 2 回目にその粒子だけビン全体を再走査する。記憶量は $O(N+B)$ であり、接触の候補数に比例する巨大な配列を作らない。$N$ は粒子数、$B$ はビン数である。比較回数は局所密度に依存する。極端な集積では 1 ビン 513 体目からステップ全体をエラーにし、入力をそのまま返す。
- `Contact::step` は同じコマンドキューの個別の入出力バッファを用いて命令を追加する。第 4 引数に正の刻みを渡すとその呼び出しだけ既定値を上書きする。`commit` と完了待ちは呼び出し元が行う。診断は粒子ごとの `float4` で、順に接触次数、法線方向の最大貫入量、接した箱壁の数、エラービットである。1 は入力範囲外、2 は重心一致、4 は探索間の次数不一致、8 は出力異常、16 はビン過密を示す。エラーが一つでもあればそのステップを採用しない。診断は次のステップで上書きされる。

## 2　接触方向と力積

形状行列を $A=a^2 I_3+(c^2-a^2)nn^\top$ とし、もう一体も同様に $B$ とする。二粒子の重心間ベクトル $d=x_B-x_A$ に対し、[Perram と Wertheim の判定](https://doi.org/10.1016/0021-9991%2885%2990171-8)を使う。[Donev ら](https://arxiv.org/abs/physics/0405089)の第 II 部第 II 節も参照。$C=(1-t)A+tB$、$w=C^{-1}d$ とおくと

$$
F(t)=t(1-t)d^\top C^{-1}d,\qquad
F'(t)=(1-t)^2w^\top Aw-t^2w^\top Bw,\qquad
F''(t)=-2(Aw)^\top C^{-1}Bw.
$$

$0\le t\le1$ での最大値が 1 未満なら内部が重なる。$d\ne0$ では二階微分が負であることは $(AC^{-1}B)^{-1}=(1-t)B^{-1}+tA^{-1}$ より分かる。GPU は 2 個の階数 1 の更新を使って逆作用を求め、区間に収まる Newton 法と二分法で最大点を探す。Newton 修正の絶対値が $2\times10^{-6}$ を切るか計 24 回で終了する。

最大点の $w$ を単位化したものを $\nu$、$s_A=A\nu/\sqrt{\nu^\top A\nu}$ とすると、両者の支持平面の重なり $\delta=\nu^\top(s_A+s_B-d)$ を貫入量とする。最大点では $d=\sqrt{F}(s_A+s_B)$ となるので、厳密計算では $\delta>0$ と内部の重なりが同値になる。この量は最小並進距離とは限らない。有限精度では接線付近の丸め誤差が残る。

力積の作用点には $(x_A+s_A+x_B-s_B)/2$ を選ぶ。この点を $P$ として腕 $r_i=P-x_i$ を使う。接触点の相対速度 $v=(u_B+\omega_B\times r_B)-(u_A+\omega_A\times r_A)$、$g=\nu^\top v$ に対し、法線方向の逆有効質量と力積を

$$
k_\nu=\sum_{i=A,B}\left(\frac1{m_i}+(r_i\times\nu)^\top I_i^{-1}(r_i\times\nu)\right),\qquad
J_n=\frac{\max(0,b-g-e\min(g,0))}{k_\nu},\qquad
b=\frac{\beta\delta}{\Delta t}
$$

とする。B に $+J_n\nu$、A に逆向きの力積を与える。更新後の接線相対速度 $v_t$ があれば、実装では $|v_t|^2>10^{-22}$ のときに限り、滑り方向 $t=v_t/|v_t|$ と同じ定義による $k_t$ を用いて B に $-\min(\mu J_n,|v_t|/k_t)t$、A に逆向きを加える。これは法線の後に接線を解く近似で、非球形では接線力積が法線速度にも影響する。

各物体が受ける力積とトルクは、粒子番号が小さい方を常に A として計算する。以下の下付き $e$ は接触辺を表す。単一接触での更新を $D_{ie}=(\Delta u,\Delta\ell)$、接触次数を $d_i$ とすると、実際に節点 $i$ に加えるのは

$$
D_i=\sum_{e=(i,j)}\chi_eD_{ie},\qquad \chi_e=1/\max(d_i,d_j)
$$

である。係数が両端で共通のため、厳密演算では各辺の線形・角運動量変化が相殺する。反発や摩擦の強さは次数によって薄まる。一度の同時更新で全接触の非貫入拘束を満たすことは保証しない。

その後 $x$ を更新し、自由回転では世界座標の $\ell$ を保って軸 $n$ を $\ell$ のまわりに $5|\ell|\Delta t/(a^2+c^2)$ だけ回す。壁を越えたときは終端姿勢の支持半径を使って箱内へ移し、壁に向かう速度に反発・摩擦を与える。壁応答は X、Y、Z 順とする。粒子間の接触は時刻の始点で調べるので、途中ですり抜けて離れる高速の二体は検出できない。

## 3　次数依存の数値散逸を分ける

粒子 $i$ の二次形式を $Q_i(D)=m_i|\Delta u|^2+m_i^2\Delta\ell^\top I_i^{-1}\Delta\ell$ とする。接触ごとの単独の運動エネルギー変化を $\Delta K_e$ と書くと、速度の線形項が相殺されるため、壁が作用する直前までの変化は

$$
\Delta K=\sum_e\chi_e\Delta K_e-D_\chi,\qquad
D_\chi=\frac12\sum_i\left(\sum_{e\ni i}\chi_e Q_i(D_{ie})-Q_i(D_i)\right).
$$

$\sum_{e\ni i}\chi_e\le1$ なので、残りの重みでゼロ更新を加えれば凸性から $D_\chi\ge0$ である。この項は元の二体則にない数値散逸である。単独の法線仕事は $gJ_n+k_\nu J_n^2/2$ で、$b=0$ なら $-(1-e^2)\min(g,0)^2/(2k_\nu)$ になる。貫入補正の効果 $C$ は、実際の法線仕事から無補正の法線仕事を引いた差に $\chi_e$ を掛けて足した非負量である。接線方向の仕事は力積の大きさを $\tau$ として $-|v_t|\tau+k_t\tau^2/2\le0$ である。壁の位置補正は速度を変えず、壁力積の仕事も非正である。従って、

$$
K_{\rm out}-K_{\rm in}
=-D_{\rm rebound}-D_{\rm friction}-D_\chi-D_{\rm wall}+C.
$$

$b>0$ の項を省くと誤る。静止状態の二球に重なりがあれば $C>0$ になり得る。接触ごとに $g<0$、$0\le g<b$、$g\ge b$ で法線仕事を展開すると、補正に伴う仕事の増加は順に

$$
L=\frac{b^2+2eb\max(0,-g)}{2k_\nu},\qquad
\frac{b^2-g^2}{2k_\nu},\qquad 0
$$

になる。従って $C\le\sum_e\chi_e L$ であり、$e=1$ でも入力から有限の上限が得られる。さらに $0\le e<1$ の場合、平方完成により補正込みの法線仕事自体は $b^2/[2k_\nu(1-e^2)]$ 以下である。全運動エネルギーの正味の増加には、各辺で $L$ とこの上限の小さい方を採って $\chi_e$ で重み付けした和を使える。

以上は接触と剛体更新の実数演算に対する導出である。熱の分配や内部エネルギーはモデル化しておらず、運動エネルギーの減少をそのまま物理的な加熱とは呼べない。下記の CPU 検算での $D$ と $C$ は格納済み入力から独立に計算した項であり、GPU での個々の浮動小数点演算の形式証明は含まない。

## 4　独立な照合と限界例

[check-contact.mm](check-contact.mm) で空間探索・外接球による枝刈りを行わず全対を列挙した。CPU 側は倍精度の一般の $3\times3$ 逆行列と 56 回の導関数の二分法を使い、$F$ の最大値で分類する。接触後の速度から接線速度を再計算し、軸の更新は四元数を使う。各ステップへの入力は実際に格納された状態である。

| 条件 | CPU 全組合せ | 接触対 | 最大次数 | 貫入量の最大差 (m) | 速度の最大差 (m/s) |
|---|---:|---:|---:|---:|---:|
| 孤立した衝突、丸めのある軸、壁、球の二進接線 | 40 | 17 | 1 | $4.68\times10^{-9}$ 以下 | $2.39\times10^{-7}$ 以下 |
| 支持平面から $\pm0.4,\pm4$ µm の近接 | 48,384 | 384 | 1 | $1.40\times10^{-8}$ 以下 | $4.71\times10^{-7}$ 以下 |
| 127 体、混合密度、補正ありとなし各 15 ステップ | 240,030 | 5,396 | 16 | $1.23\times10^{-8}$ 以下 | $2.08\times10^{-7}$ 以下 |
| 単一ビンに 512 体を集中 | 130,816 | 130,816 | 511 | $1.27\times10^{-8}$ 以下 | $7.57\times10^{-8}$ 以下 |

419,270 組のうち接触は 136,613 対で、全粒子の接触次数と壁接触数が一致した。GPU の全対 ID 列の保存は行っていない。GPU 出力から評価した運動エネルギーと第 3 節の CPU 収支の差は、初終の運動エネルギーの和に 1 J を加えた値で割ると最大 $6.99\times10^{-8}$ 以下。壁なしでの線形・角運動量変化は、初終の各粒子の対応するノルムを合算して各 SI 単位で 1 を加えた値で割ると、それぞれ $2.12\times10^{-8}$、$2.72\times10^{-8}$ 以下であった。513 体の過密、異常な半径、重心一致、無効座標、狭すぎる探索範囲についてはエラー経路を確認した。

時間刻みの反例も試験に含めた。半径 0.04 m、重心間隔 0.20 m の二球を互いに向けて各 50 m/s で動かした。0.003 s の単一ステップでは見逃し、8 等分すると 1 回検出して跳ね返った。これは特定の対での回復であり、8 分割による全衝突の捕捉保証はない。また、既存の重なり $\delta$ を固定したまま時間刻みを短くすると $b=\beta\delta/\Delta t$ が増大する。補正を使う場合は、刻みを小さくするだけで運動エネルギーの上限が下がるとは限らない。

### 格納値だけを使った丸め誤差の符号

二つの厳密な保存条件を用意した。実数演算では両条件で運動エネルギー変化がゼロとなる。基準軌道を生成せず、格納前後の二進数を直接比較する。

1. 等質量球の正面弾性衝突で $e=1,\mu=\beta=0$、回転なしとする。二球の速度の二乗和の前後差は運動エネルギー差と同符号である。速度を $2^{28}$ 倍して整数化し、64 ビット符号付き整数で二乗和の差を求めた。
2. $c<a$ の自由回転で $\ell=(0,0,\ell_z)\ne0$ が変わらなければ、回転エネルギーは $n_z^2/(n^\top n)$ に対して厳密に減少する。この比の前後差を、軸成分を $2^{28}$ 倍してから 128 ビット符号付き整数の交差積で比較した。

両方で絶対値が 1 以下かつスケール後に整数であることをまず検査した。従って二乗和は $3\cdot2^{56}$ 以下、比較に使う積は $3\cdot2^{112}$ 以下となり、整数演算は桁あふれしない。

| 条件 | 増加 | 減少 | 変化なし | 最大相対変化量の近似値 |
|---|---:|---:|---:|---:|
| 256 組の正面弾性衝突 | 48 | 130 | 78 | $6.35\times10^{-7}$ |
| 256 体の自由回転 | 162 | 94 | 0 | $1.52\times10^{-8}$ |

正面衝突で 32 ビット浮動小数点のまま二乗和を比較すると、非ゼロの変化を 23 件取りこぼした。これらは指定した装置とコンパイル条件で生じた格納値の差であり、連続体の発熱の測定ではない。

## 5　同時衝突だけで生じる散逸と二つの補正案

### 正四面体の反例

同じ半径・質量の球を正単体の頂点に置く。三次元では $N=2,3,4$ であり、すべての辺が少しだけ球の直径より短いとする。初速を $u_i=-\omega(x_i-\bar x)$、$\omega>0$ とし、回転、摩擦、貫入補正はなく、$e=1$ とする。各対では速度の法線成分が入れ替わり、$\Delta u_{ij}=\omega(x_i-x_j)$ となる。すべての対が完全弾性衝突である。ところが、$d_i=N-1$ なので第 2 節の同時更新では

$$
u_i^+=\frac{\omega}{N-1}(x_i-\bar x),\qquad
\frac{K^+}{K^-}=\frac{1}{(N-1)^2}.
$$

正四面体では運動エネルギーの $8/9$ が $D_\chi$ として失われる。これは貫入量を正の側からゼロに近づけても残る。接触の瞬間をどう扱うかは別の問題である。

GPU 上で中心 $(1,1,1)$ からの座標を $(\pm h,\pm h,\pm h)$ とし、負号が偶数個になる 4 頂点を使った。$h=463/16384$ m、半径 0.04 m、$\omega=16$ s⁻¹ とすると、検出した貫入量は約 70.69 µm、エネルギー比は 0.11111117 となった。以下の二つの CPU 試作法では、同じ入力で速度が反転し、比が 1 に戻る。いずれも GPU の既定の更新には組み込んでいない。

### 接触方向を使う方法

$Q_i$ に対応する内積で非ゼロの単独更新を $z_{ie}=D_{ie}/\sqrt{Q_i(D_{ie})}$ と正規化する。グラム行列の各行について

$$
r_{ie}=\sum_{f\ni i}|\langle z_{ie},z_{if}\rangle_i|,\qquad
w_e=\frac{Q_i(D_{ie})+Q_j(D_{je})}
{r_{ie}Q_i(D_{ie})+r_{je}Q_j(D_{je})}
$$

とおく。ゼロ更新は和から外し、両端ともゼロなら $\chi_e$ を使う。試作では次数が 32 を超える端に限り $r_{ie}=d_i$ で上から押さえる。$1\le r_{ie}\le d_i$ なので $\chi_e\le w_e\le1$ となる。

二次形式を展開し、各交差項に $2|ab|\le a^2+b^2$ を適用すると

$$
Q_i\left(\sum_{e\ni i}w_eD_{ie}\right)
\le\sum_{e\ni i}r_{ie}w_e^2Q_i(D_{ie})
$$

が従う。全粒子について右辺を足すと、重みの定義により $\sum_i\sum_{e\ni i} w_e Q_i(D_{ie})$ になる。従って $D_w\ge0$ である。正四面体では辺方向同士の内積が $1/2$ なので、$r_{ie}=2$、$w_e=1/2$ である。ただし $D_w\le D_\chi$ は保証されない。

### 連結成分ごとの倍率を使う方法

非ゼロの力積を持つ接触辺だけで連結成分を作り、各成分内で以下を計算する。$\chi_e$ はゼロ力積の接触を含めた元の次数で決める。

$$
A=\frac12\sum_i\sum_{e\ni i}\chi_e Q_i(D_{ie}),\quad
B=\frac12\sum_i Q_i(D_i),\quad
W=\sum_e\chi_e\Delta K_e,\quad
M=\min_{e\ {\rm active}}1/\chi_e .
$$

すべての辺の力積を共通倍率 $s$ で変えると、変更後の収支は

$$
\Delta K(s)=sW-D(s),\qquad D(s)=sA-s^2 B.
$$

$B=0$ または $W>0$ のときは $s=1$ に据え置く。それ以外では $s_*=\min(A/B,M)$ を候補とし、$A\le(s_*+1)B$ のときだけ採用する。

**保証**　実数演算では $D(1)=A-B\ge0$ より $s_*\ge1$ である。$s_*\le M$ から各辺の重みは 1 を超えず、$s_*\le A/B$ から $D(s_*)\ge0$ である。また、

$$
D(s_*)-D(1)=(s_*-1)[A-(s_*+1)B]
$$

なので採用時も $0\le D(s)\le D(1)$ である。正の $W$ は増幅しないため、第 3 節の正味のエネルギー増加の上限も保たれる。両端に同じ倍率を掛けるので作用・反作用と角運動量も保つ。正四面体では $A/B=3/2$ を採用する。この保証は単一ステップ内の数値散逸についてのものである。$sW$ も変わるため、最終的な運動エネルギーが常に大きくなるとは限らない。

### CPU 上の比較

同一の入力ごとに三通りの更新を計算し、壁処理の前で運動エネルギーの収支を検査した。最初の二行は各 32 体の独立な 64 配置を共通に使った。接触は延べ 1,760 対、$\mu$ は 0 と 0.35、反発係数は 1 と 0.05 の組合せである。最後の行は第 4 節の 127 体の GPU 走行中に得た 30 入力を使った。値は入力ごとの散逸項を合計した J である。成分数は非ゼロの力積を持つ接触グラフについて倍率を変更した数と全数を示す。

| 条件 | 既定 $D_\chi$ | 方向を使う $D_w$ | 成分ごとの $D(s)$ | 成分数 |
|---|---:|---:|---:|---:|
| 32 体、$\beta=0$ | 2.729216 | 1.384598 | 0.636494 | 285 / 363 |
| 32 体、$\beta=0.18$ | 36.212560 | 35.729628 | 36.199583 | 5 / 369 |
| 127 体、補正あり・なし | 12.361350 | 24.655482 | 12.149821 | 132 / 234 |

方向を使う方法は最後の条件で数値散逸が増えた。成分ごとの方法では、最初の行で単独の接触仕事の重み付き和が $-1.445717$ J から $-2.962899$ J に変化した。これらの値は試作法を全期間にわたり繰り返した軌道の精度を示さない。非貫入の保証、剛体同時衝突の解の一意性、GPU 実装の速度は未検証である。

## 6　近傍照会の順序のみを変えた実機比較

物体番号と空間上の位置関係が崩れると、同じ SIMD グループのレーンが互いに遠い場所を探索する。`ctSort` は隣接ビンの粒子数に SIMD 前置和を適用し、空いている出力バッファに照会順の索引を作る。`ctFind` がこの順で粒子を照会し、元の粒子番号で結果を書き戻す。物体の状態配列そのものの並べ替えは不要である。照会順が異なっても、各粒子の加算は同じビン順・番号順である。

検査では `KASUMI_CONTACT_BY_ID` を付けて照会順の変更だけを無効にした対照を用意した。ビン構築、整列、候補の 8 件ずつの処理、接触数計算、力積、剛体更新、壁応答、診断はいずれのビルドにも含めた。接触相手 7 件までの一時記録は 3 件を各行の次数の隣に置き、4 件を診断領域に置く。補助領域は両方式とも $36N+4(B+1)$ バイトである。入力・出力の剛体配列はこれとは別に合計 $128N$ バイトである。

Apple M4 Max、macOS 27.2.1、Xcode 27.2、Metal コンパイラ 32023.922 で時間刻みを 0.003 s、箱を $20\times5\times20$ m とし、鉛直を第 2 軸にした。既定の 100 万体の中心位置は $200\times25\times200$ の配列で、間隔は横 0.10 m、鉛直 0.09 m、奥行き 0.10 m とした。200 万体では鉛直 50 層に増やした。半径 $a$ は 0.040〜0.045 m、$c$ は 0.032〜0.040 m、密度は一律 1,000 kg/m³ である。初速には交互に反対向きの成分と擾乱を加えた。

- `ordered` は初期配置の並びに近い順に、`shuffled` はそれをランダムな順に格納する。
- `cluster` は間隔を各方向に 0.80、0.88、0.80 倍して中心にも擾乱を与え、初期の重なりを意図的に大きくした負荷試験である。最大貫入量は 0.02104 m で、微小な重なりだけを対象にした試験ではない。

各ビルドを 3 ステップ予熱し、同一初期配列に戻して 128 ステップを計測した。比較する順はステップごとに交互に入れ替えた。各ケース 1 回の測定で、各ステップの GPU タイムスタンプ差の中央値と 95 パーセンタイルを示す。速度比は番号順の中央値を空間順の中央値で割った値、勝数は空間順の方が短かったステップ数である。

| 体数 | 配置 | 延べ接触対 | 番号順中央値 (ms) | 空間順中央値 (ms) | 空間順 p95 (ms) | 速度比 | 勝数 / 128 |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1,000,000 | ordered | 18,531,839 | 1.987 | 1.937 | 3.104 | 1.025 | 66 |
| 1,000,000 | shuffled | 18,531,935 | 5.581 | 2.729 | 3.337 | 2.045 | 128 |
| 1,000,000 | cluster | 150,072,746 | 4.670 | 4.923 | 5.925 | 0.949 | 42 |
| 2,000,000 | ordered | 37,705,665 | 4.390 | 3.706 | 5.046 | 1.185 | 88 |
| 2,000,000 | shuffled | 37,705,747 | 18.478 | 6.016 | 9.891 | 3.071 | 128 |
| 2,000,000 | cluster | 330,753,403 | 10.146 | 10.440 | 12.926 | 0.972 | 47 |

6 条件の合計は 1,152,000,000 体・ステップ、延べ 593,301,335 接触対である。各条件で入力番号を固定すると、両ビルドの全 64 バイトの剛体状態と 16 バイトの診断がステップごとに一致した。異なる入力番号の間では隣接粒子の加算順が変わるため、`ordered` と `shuffled` の延べ接触対は異なる。すべての体が最終時点で初期位置から 1 µm より大きく移動した。接触のあった時刻は `cluster` で 128 回、他で 127 回だった。`cluster` では両体数で空間順が遅く、200 万体では中央値が 10 ms を超えた。200 万体での単発の最大は `shuffled` で 11.75 ms、`cluster` で 13.30 ms であった。CPU 読戻し、画面表示、流体計算を含めたフレーム時間とは異なる。

## 7　再現手順

Apple Silicon の Mac で Xcode の Metal コンパイラを使用し、`kasumi-transport` 内で実行する。

```sh
set -eu
p=build/contact
mkdir -p "$p"
printf '#include "Contact.metalh"\n' > "$p/test.metal"
for mode in test by-id; do
    opts=
    if [ "$mode" = by-id ]; then opts=-DKASUMI_CONTACT_BY_ID; fi
    xcrun -sdk macosx metal -std=metal3.1 -mmacosx-version-min=14.0 \
        -fno-fast-math -Wall -Werror $opts -I. -c "$p/test.metal" -o "$p/$mode.air"
    xcrun -sdk macosx metallib "$p/$mode.air" -o "$p/$mode.metallib"
done
xcrun -sdk macosx clang++ -std=c++20 -O3 -ffp-contract=off -fobjc-arc \
    -mmacosx-version-min=14.0 -Wall -Wextra -Werror -I. -framework Foundation \
    -framework Metal check-contact.mm -o "$p/check-contact"
"$p/check-contact" --cpu
MTL_DEBUG_LAYER=1 "$p/check-contact" "$p/test.metallib"
for count in 1000000 2000000; do
    for mode in ordered shuffled cluster; do
        "$p/check-contact" "$p/test.metallib" --compare "$p/by-id.metallib" \
            "$count" 128 "$mode" --log > "$p/$count-$mode.log"
        tail -3 "$p/$count-$mode.log"
    done
done
```

`--cpu` は第 5 節の 32 体の検査だけを実行する。`--compare` 以降の引数を `--bench 1000000 128 ordered` に置き換えると、単独実行の所要時間も得られる。`host_check_ms_p50` は照会を空間順にした方式で、CPU の命令作成・完了待ち・全診断の読み戻しまで含む値である。`host_s` は試験ループ全体であり、比較時には両方式と全バイトの照合を含む。

## 付録　Lean 4 による部分検証

次のコードは `../research/proofs/lean-toolchain` と同じ Lean 4.19.0、mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` で検査した。全四定理が出力した依存公理は `propext`、`Classical.choice`、`Quot.sound` のみである。

- `row` は任意の有限個の非負重みについて、重みの和が 1 以下であれば二乗の凸性が成り立つことを示す。第 3 節で慣性の主軸に沿う各成分に適用できる。
- `safe` は $B\le A$、$1\le M$ の下で、第 5 節の倍率選択が散逸の上下限と正味の仕事の上限を保つことを示す。
- `correction` は法線仕事を $2k_\nu$ 倍した量について、第 3 節の補正の上限と平方完成による上限を示す。
- `tetrahedron` は $K^-=1$ で正規化した $A=8/3,B=16/9$ から反例の散逸と補正後の値を確認する。

これらはスカラー量に対する命題である。形状判定、球の配置からの $A,B$ の導出、GPU の命令列、連成流体の安定性までは検証対象に含めていない。研究ディレクトリと同じ mathlib がビルド済みの Lake プロジェクトのパスを `MATHLIB_PROJECT` に設定すると、次のように抽出して検査できる。

```sh
set -eu
mkdir -p build/contact
src="$PWD/build/contact/ContactEnergy.lean"
awk '/^```lean$/{p=1;next} /^```$/{p=0} p' CONTACT.md > "$src"
test -s "$src"
(cd "$MATHLIB_PROJECT" && lake env lean --trust=0 -DwarningAsError=true "$src")
```

```lean
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Kasumi.ContactEnergy
theorem row (s : Finset ℕ) (w x : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i*x i)^2 ≤ ∑ i ∈ s, w i*(x i)^2 := by
  let m := ∑ i ∈ s, w i*x i
  have hc : 0 ≤ ∑ i ∈ s, w i*(x i-m)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have h : (∑ i ∈ s, w i*(x i-m)^2) =
      (∑ i ∈ s, w i*(x i)^2) - m*(2*m) + (∑ i ∈ s, w i)*m^2 := by
    calc
      _ = ∑ i ∈ s, (w i*(x i)^2 - w i*x i*(2*m) + w i*m^2) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul]
  change m^2 ≤ _
  nlinarith only [hc, h, mul_le_mul_of_nonneg_right hs (sq_nonneg m)]

def D (A B s : ℝ) := s*A - s^2*B
def scale (A B W M : ℝ) :=
  let t := min (A/B) M
  if 0 < B ∧ W ≤ 0 ∧ A ≤ (t+1)*B then t else 1

theorem safe (A B W M : ℝ) (h : B ≤ A) (hm : 1 ≤ M) :
    let s := scale A B W M
    1 ≤ s ∧ s ≤ M ∧ 0 ≤ D A B s ∧ D A B s ≤ D A B 1 ∧
      s*W - D A B s ≤ max 0 W := by
  simp only [scale]
  split
  · rename_i ok
    obtain ⟨hb, hw, ht⟩ := ok
    let t := min (A/B) M
    have h1 : 1 ≤ t := le_min ((le_div_iff₀ hb).mpr (by simpa using h)) hm
    have h2 : t * B ≤ A := (le_div_iff₀ hb).mp (min_le_left _ _)
    have h3 : 0 ≤ D A B t := by
      unfold D
      nlinarith only [mul_nonneg (zero_le_one.trans h1) (sub_nonneg.mpr h2)]
    refine ⟨h1, min_le_right _ _, h3, ?_, ?_⟩
    · unfold D
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr ht)]
    · exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos
        (zero_le_one.trans h1) hw).trans h3)).trans (le_max_left _ _)
  · have hn : 0 ≤ D A B 1 := by simpa [D] using sub_nonneg.mpr h
    exact ⟨le_rfl, hm, hn, le_rfl, (sub_le_self _ hn).trans
      (by simpa only [one_mul] using le_max_right (0 : ℝ) W)⟩

def work (g e b : ℝ) :=
  let j := max 0 (b - g - e * min g 0)
  2*g*j + j^2

theorem correction (g e b : ℝ) (hb : 0 ≤ b) (he : 0 ≤ e) :
    let w₀ := -(1-e^2) * (min g 0)^2
    0 ≤ work g e b - w₀ ∧
    work g e b - w₀ ≤ b^2 - 2*e*b*min g 0 ∧
    (1-e^2)*work g e b ≤ b^2 := by
  simp only [work]
  rcases le_total g 0 with hg | hg
  · have hp := mul_nonpos_of_nonneg_of_nonpos he hg
    rw [min_eq_left hg, max_eq_right (show 0 ≤ b - g - e*g by linarith)]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [sq_nonneg b, mul_nonpos_of_nonneg_of_nonpos hb hp]
    · exact le_of_eq (by ring)
    · nlinarith only [sq_nonneg (e*b + (1-e^2)*g)]
  · rw [min_eq_right hg, mul_zero, sub_zero]
    rcases le_total g b with ht | ht
    · rw [max_eq_right (sub_nonneg.mpr ht)]
      have hs : 0 ≤ b^2-g^2 := by nlinarith
      refine ⟨?_, ?_, ?_⟩
      · nlinarith only [hs]
      · nlinarith only [sq_nonneg g]
      · nlinarith only [sq_nonneg g, mul_nonneg (sq_nonneg e) hs]
    · rw [max_eq_left (sub_nonpos.mpr ht)]
      simp [sq_nonneg]

theorem tetrahedron :
    D (8/3) (16/9) 1 = 8/9 ∧
    scale (8/3) (16/9) 0 3 = 3/2 ∧ D (8/3) (16/9) (3/2) = 0 := by
  norm_num [D, scale, min_def]

end Kasumi.ContactEnergy
#print axioms Kasumi.ContactEnergy.row
#print axioms Kasumi.ContactEnergy.safe
#print axioms Kasumi.ContactEnergy.correction
#print axioms Kasumi.ContactEnergy.tetrahedron
```
