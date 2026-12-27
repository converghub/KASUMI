# 同時接触の数値散逸を成分ごとに減らす局所力積補正

## 要旨

同時に接触する複数の剛体に対して、二体則を次数で薄めて足すと、それぞれの衝突が弾性でも大きな運動エネルギーを失う。[既定則](CONTACT.md) では正四面体の中心に向かう四球が一度に衝突すると運動エネルギーの $8/9$ が消える。ここでは、単独の法線仕事が非正になる辺だけを選び、その辺で結ばれた小さな連結成分では一つの二次式を解く。大きな連結成分では両端の情報で計算できる別の二次不等式を使う。

実数演算ではどちらの方法も、同じ入力における次数重み付けの数値散逸を下回るか同値に保ち、重み付き二体仕事の総和を増やさない。四球の例では全反発係数で同時更新に由来する数値散逸がゼロになる。ただし、総運動エネルギーが元の方式より大きくなるのは反発係数が $1/5$ を超える場合だけである。

[Smith ら](https://www.cs.columbia.edu/cg/rosi/rosi.pdf) は同時衝突の運動エネルギー保存と対称性などを、[Vouga ら](https://doi.org/10.1145/3072959.3073689) は衝突処理の有限停止を論じた。[Tonge ら](https://www.richardtonge.com/papers/Tonge-2012-MassSplittingForJitterFreeParallelRigidBodySimulation-preprint.pdf#page=4) は接触数に応じて質量を分割する並列反復法を示した。本稿の評価量は、既定の二体則を一度だけ同時に適用した際の重み付き単独仕事と実際の仕事との差である。各辺の非貫入、実験との一致、他解法に対する優位や先行性は主張しない。流体との連成を含めた検証には、別に流体力と物体反力の仕事の検査が必要になる。

## 1　基準にする仕事

[Contact.metalh](Contact.metalh) の形状、接触検出、力積の方向と作用点、慣性、回転、壁応答を共通とする。以下は壁が作用する前の比較である。$i$ 番目の剛体の速度と質量あたり角運動量の増分を $d=(\Delta u,\Delta\ell)$ とする。慣性モーメントを $I_i$、質量を $m_i$ とし、運動エネルギーの二次形式を

$$
Q_i(d)=\|d\|_i^2=m_i |\Delta u|^2+m_i^2\Delta\ell^\top I_i^{-1}\Delta\ell
$$

と定める。$i$ に接続する接触辺 $e$ の数を $n_i$ とする。力積ゼロの接触も数える。辺 $e=(i,j)$ の分母を $k_e=\max(n_i,n_j)$、既定の重みを $w_e=1/k_e$ とする。同じ状態から辺 $e$ の二体だけを更新したときの増分を $d_{ie},d_{je}$、二体の運動エネルギー変化を $W_e$ とする。既定則の増分と散逸は

$$
p_i=\sum_{e\ni i} w_e d_{ie},\quad
A_i=\sum_{e\ni i} w_e Q_i(d_{ie}),\quad B_i=Q_i(p_i),\quad
D_0=\frac12\sum_i(A_i-B_i).
$$

$\sum_{e\ni i}w_e\le1$ により $A_i\ge B_i$ である。各辺を共通の倍率 $1+t_e$ で拡大し、$0\le t_e\le k_e-1$ とする。両端で同じ重みを使うと、各作用点で線形・角運動量の増分が打ち消し合う。$z_i=\sum_e w_e t_e d_{ie}$ とおくと、更新後の収支は

$$
\Delta K=\sum_e w_e(1+t_e)W_e-D(t),
\quad 2D(t)=\sum_i\left[\sum_{e\ni i}w_e(1+t_e)Q_i(d_{ie})-Q_i(p_i+z_i)\right].
$$

$D(t)$ を小さくしても、重みの変化によって単独仕事の寄与も変わる。ここに現れる負の仕事は運動エネルギーの減少である。内部エネルギーへの変換や物理的な加熱を仮定していない。

### 倍率を動かせる辺

法線速度を $g$、反発係数を $r$、貫入補正速度を $b=\beta\delta/\Delta t$ とする。非ゼロの力積を持ち、$k_e>1$ かつ

$$
b\le (1-r)\max(0,-g)
$$

の辺だけを対象とし、それ以外では $t_e=0$ とする。この条件の下で $g<0$ だから、補正込みの単独法線仕事の符号は $(b-rg)^2-g^2\le0$ で決まる。実装の接線処理は単独で仕事を増やさないため $W_e\le0$ となる。したがって $\sum_e w_e t_e W_e\le0$ である。補正の正の寄与と反発・摩擦の負の寄与を別々に見ると、それぞれの大きさは増え得る。

## 2　小さな連結成分は一本の二次式で解く

対象の辺だけでグラフを作る。各連結成分 $G$ の内部で共通の $t$ を使う。$i\in G$ に接続する対象外の辺も $p_i,A_i,B_i$ には必ず含める。対象の辺に限った一次・二次の和を

$$
s_i=\sum_{e\ni i,\ e\in G}w_e d_{ie},\qquad
E_i=\sum_{e\ni i,\ e\in G}w_e Q_i(d_{ie})
$$

とする。$z_i=t s_i$ として展開すると、その成分に属する節点の散逸の二倍は

$$
2D_G(t)=c-t(at+b_1),\quad
a=\sum_{i\in G}Q_i(s_i),\quad
b_1=\sum_{i\in G}(2\langle p_i,s_i\rangle_i-E_i),\quad
c=\sum_{i\in G}(A_i-B_i).
$$

**補正の選択。** $m=\min_{e\in G}(k_e-1)$ とする。$a>0,c>0,am+b_1>0$ のとき

$$
t=\min\left(m,\frac{\sqrt{b_1^2+4ac}-b_1}{2a}\right)
$$

とし、ほかでは $t=0$ とする。$0\le 2D_G(t)\le c$ を満たし、$[0,m]$ 内で $D_G\ge0$ を保つ共通倍率の中で $D_G$ を最小化する。

**証明。** 正根に届く場合は散逸ゼロである。正根に届かない場合、凸関数 $t(at+b_1)$ は区間の両端のうち大きい側で最大となる。$c=0$ なら現状の散逸ゼロが最小である。$a=0$ なら $s_i=0$ が全節点で成り立つので $b_1\le0$ である。

実装では各節点で最大 8 節点まで探索する。いずれかの節点の接触次数が 8 以上、または成分に 9 節点以上が含まれると、当該成分は丸ごと次節の方法を使う。探索の打ち切りで辺を削除しない。判定が一致する根拠は、対象辺が両方向で同じであれば、上限を超える成分をどの節点からたどっても途中で上限に達することによる。探索完了した成分は、節点番号を昇順に並べてから各和を評価する。これにより両端の浮動小数点加算順をそろえられる。

## 3　大きな連結成分は辺ごとに保証する

補正前の分散と補正による減少量の双方を局所化する。$q_{ie}=Q_i(d_{ie})$ とし、

$$
C_{ie}=2\langle p_i,d_{ie}\rangle_i-q_{ie},\quad
V_{ie}=Q_i(d_{ie}-p_i)+(k_e/n_i-1)B_i.
$$

$n_i>0$ の節点では $V_{ie}\ge0$ であり、$\sum_{e\ni i}w_e V_{ie}=A_i-B_i$ である。$T_i$ を任意の $[0,1]$ 内の値とする。次の二次式を作る。

$$
P_{ie}(t)=(1-T_i^2)V_{ie}-t[(1+T_i)C_{ie}-T_i q_{ie}+t q_{ie}].
$$

**辺ごとの選択。** 変更可能な辺で $C_{ie}+C_{je}\ge0$ のときだけ、$[0,1]$ で $P_{ie}(t)+P_{je}(t)\ge0$ を満たす最大の $t$ を選ぶ。二次式の定数項は非負なので、前節と同じ形の根を 1 で制限すればよい。実装の $T_i$ は $B_i>0$ のとき $A_i/B_i-1$ を $[0,1]$ 内に収めた値、$B_i=0$ のときは 0 を使う。力積が非ゼロの辺が両端ともこの一辺だけなら、変更可能な場合に限り、単独衝突に戻す $t=k_e-1$ をその辺で使う。この場合の両端の散逸はゼロであり、他の辺の増分には影響しない。こうした二節点は次の証明から取り除ける。

**上下限の証明。** $D_0-D(t)$ は次の等式から非負である。

$$
2[D_0-D(t)] = \sum_i\sum_{e\ni i} w_e t_e C_{ie}+\sum_i Q_i(z_i).
$$

下限には $y_{ie}=(T_i-t_e)d_{ie}$ を導入する。二乗を展開すると

$$
2D(t)=
\sum_i\sum_{e\ni i}w_e P_{ie}(t_e)
+\sum_i\left[\sum_{e\ni i}w_e Q_i(y_{ie})-
Q_i\left(\sum_{e\ni i}w_e y_{ie}\right)\right].
$$

右辺後半は重みの和に関する凸性から非負である。右辺前半は変更する辺では両端を合わせて非負で、$t_e=0$ の辺では片端ずつ非負である。よって $0\le D(t)\le D_0$ である。小さな成分と大きな成分をまたぐ辺は対象外なので、その寄与を節点ごとに分けて両方の証明を併用できる。

## 4　正四面体での符号反転

同質量、等半径の四球を正四面体の頂点に置き、中心に向かう初速を位置に比例させる。初期回転、摩擦、貫入補正はゼロとする。$K_\mathrm{in}=1$ に正規化すると、各二体力積は弾性衝突の $(1+r)/2$ 倍であり、

$$
A=\tfrac12\sum_i A_i=\frac23(1+r)^2,\quad
B=\tfrac12\sum_i B_i=\frac49(1+r)^2,\quad
W=\sum_e w_e W_e=-\frac23(1-r^2).
$$

両方式の補正で $t=1/2$ となる。$D_0=2(1+r)^2/9$、補正後の $D=0$ であり、最終運動エネルギーの差は

$$
K_{\rm new}-K_{\rm degree}
=r^2-\left(\frac{1-2r}{3}\right)^2
=\frac{(5r-1)(1+r)}9.
$$

したがって反発係数が $1/5$ より小さいと総運動エネルギーは元の方式より減る。完全弾性では $1/9$ から 1 に戻る。この例は初期の重なりを任意に小さくしても成立する。

### 格納値での符号の検査

半径 $a=0.04$ m の同質量球を中心 $(1,1,1)$ から $(\pm h,\pm h,\pm h)$ のうち負号が偶数個の 4 方向へずらす。$h=463/16384$ m、初速は各ずれの $-16$ 倍とした。一様球では全運動エネルギーと同符号の比較量として

$$
S=\frac{4a^2}m K=\sum_{i=1}^4 (2a^2|u_i|^2+5|\ell_i|^2)
$$

を使える。格納値の絶対値が 1 以下であることを確認する。試験中に角運動量の残差が小さすぎて $2^{56}$ 倍しても整数にならなかった。そこで binary32 の各成分を $2^{-149}$ 単位で分解し直した。$2^{596}S\le84\cdot2^{596}$ なので 640 ビットの非負整数による正確な比較ができる。

Apple M4 Max で、$r=3355443/16777216$ のときに符号の逆転が起きた。これは単精度で 0.2 に最も近い値の一つ下である。理論式は初期運動エネルギーに対して約 $-7.95\times10^{-9}$ の差を予測した。保存された出力を整数で比較すると差は正で、比の近似値は $+2.64\times10^{-8}$ である。各速度成分の絶対値が $3034317/2^{25}$ から $3034318/2^{25}$ に増え、角運動量成分の絶対値も全て増えた。この保存値に対する計算を付録の `stored_sign` で検査した。

## 5　単体検査

Apple M4 Max、Xcode 27.2、Metal 32023.922、`-fno-fast-math`、Metal API Validation 有効。CPU 側は全対の形状判定、一般の 3×3 逆行列、54 回の二分法、連結成分を求める union-find、倍率を求める 64 回の二分法を使う。連続する流体計算は含めない。

| 単独試験 | 既定の数値散逸 (J) | 辺補正 (J) | 小成分と辺補正の併用 (J) | 変更した辺数（併用） |
|---|---:|---:|---:|---:|
| 32体64配置、貫入補正なし | 2.729217 | 1.698959 | 0.662835 | 654 |
| 同じ配置、補正係数0.18 | 36.212561 | 36.157633 | 35.593586 | 61 |
| 127体16配置 | 23.473030 | 未測定 | 22.625517 | 360 |
| 同一ビン512体 | 0.620606 | 未測定 | 0.617543 | 8,284 |

32 体の試験は [既定則の試験](CONTACT.md) と同じ乱数列で、両条件とも接触は延べ 1,760 対。貫入補正なしでは数値散逸が約 75.7% 減り、二体仕事も $-1.445717$ J から $-2.940924$ J に変わった。補正後でも接近中の対が CPU 判定で 398 対残る。補正係数 0.18 では正の仕事を拡大しない制約により効果が小さい。同一ビン 512 体では全 130,816 対を検出し、513 体では異常を通知して入力を保った。速度の CPU との差の最大値は $2.08\times10^{-6}$ m/s 未満だった。

### 209万7,152体の一回更新

20×5×20 m の箱に 128×32×128 組の正四面体を間隔 $5/32$ m で置き、粒子番号を全単射で置換した。全 3,145,728 対を同時に処理し、全粒子で次数 3、壁接触なし、異常なし。完全弾性での運動エネルギーの残存比は既定の 0.111111169702 から 0.999999736384 に戻り、初速を反転した値からの速度差は最大 $1.04\times10^{-7}$ m/s 未満だった。報告された数値散逸は 153,249.5625 J から 0.0625 J となった。独立な四球の集合での一回更新であり、全物体が一つの連結成分である場合や、長時間の水槽試験に外挿できない。

### 参照軌道なしの収支残差の区間

実機で保存した更新前後の運動エネルギー差と、GPU が記録した各項との不一致を

$$
\varepsilon=(K_{\rm out}-K_{\rm in})-(C-H-D-R-F)
$$

で表す。ここでは $C$ が貫入補正仕事、$H$ が壁損失、$D$ が多体更新の数値散逸、$R$ が反発損失、$F$ が摩擦損失である。格納された軸を数学的に正規化すると、$J=(n\cdot\ell)^2/(n\cdot n)$ を使って

$$
K/\pi=\tfrac23\rho a^2 c
\left(|u|^2 + \frac{5J}{2a^2}+\frac{5(|\ell|^2-J)}{a^2+c^2}\right)
$$

は各粒子で有理数になる。各粒子で $K/\pi$ の前後差を厳密に計算し、$2^{-149}$ 単位で下と上へ丸める。和に対して mathlib の円周率の小数点以下 20 桁の区間を適用し、記録された仕事の二進値を正確に加減する。

289 更新、延べ 10,804 体の記録で、残差が正 145 件、負 144 件、未確定 0 件、最大絶対値の上限 $2.592\times10^{-7}$ J、区間幅の最大値 $7.42\times10^{-21}$ J 未満だった。これは保存した仕事との不一致を挟む区間である。連続解の誤差、個別の物理仕事の正しさや代表的な長時間計算での精度までは保証しない。

初期実装では摩擦を他の仕事項の差で求めた結果、289 件のうち 68 件で負の値が記録された。現在は接線速度と力積から直接計算し、同じ試験で負値は 0 件になった。二方式の物体の格納状態は全件で一致した。数値散逸の格納値には依然として負の値が 13 件あり、最小値は約 $-1.19\times10^{-7}$ J である。ゼロへの切り上げはしていない。実数上の保証は GPU の丸めを含まない。

## 実装と接続

既存の `transport.metal` で `Contact.metalh` に加えて `Cluster.metalh` を読み込める。多重取り込みを防ぐ設定を双方に含めている。ホストで `#include "Cluster.hpp"` を使い、`Contact` の代わりに `Cluster` を構築する。引数の先頭 3 個と `step` の先頭 4 個、`diagnostics()` の出力は共通である。

```cpp
Cluster solver(dev, library, params, /* audit */ true, /* grouped */ true);
solver.step(command, input, output, dt, /* correct */ true);
id<MTLBuffer> work = solver.ledger();
```

- `correct=false` は既存の `ctApply` に切り替える。`grouped=false` は第 3 節の辺ごとの補正だけを使う。対象の辺が存在しない場合は補正を行わないが、積と除算の順による最下位ビットの違いはあり得る。
- `audit=true` かつ `correct=true` の場合、`ledger()` は粒子ごとに `ClusterLedger` を 1 個返す。ほかの場合は `nil` になる。単位は J。`loss` は順に $D_0,D(t)$、反発と摩擦による散逸。`correction` は貫入補正の仕事、壁による損失、変更した辺数、最大の $t_e$。`check` は既定と補正後の重み付き単独仕事、$D_0-D(t)$ の展開式における一次項と二次項。最大値は粒子間の最大、ほかは合計する。辺を 1 回だけ数える項は小さい方の粒子番号に加算する。粒子別の $D(t)$ は負になり得る。
- 可視化や累積には同一キューで `step` を呼ぶ間に診断を別バッファへ退避する。次の呼び出しは診断を上書きする。各ステップで `diagnostics().w` を検査する必要がある。既定の異常ビットに加えて、補正や収支の演算異常を 32 で報告する。異常を含む更新は採用しない。
- 体数 $N$、ビン数 $B$ の場合、既定の $36N+4(B+1)$ バイトに加え、両補正で $32N$ バイト、グループ化で $48N$ バイト、収支出力で $48N$ バイトを使う。使わない後二者には各 48 バイトのダミー領域がある。入出力の剛体配列は別に $128N$ バイト。セル内の 513 体以上は既定則と同様にエラーになる。
- `clPredict` は接触グラフと補正候補を作り、`clPlan` は各成分の倍率を求め、`clResolve` が剛体を更新する。`ctInsert`、`ctSort`、`ctFind` を先に呼ぶ。成分の倍率は既に不要になった出力用剛体バッファの一部に保存する。大きな成分では力積を再計算し、次数が 8 以上でも隣接ビンをすべて走査する。

## 再現手順

Apple Silicon の Mac と Metal コンパイラを含む Xcode を用い、`kasumi-transport` 内で実行する。

```sh
set -eu
p=build/cluster
mkdir -p "$p"
xcrun -sdk macosx metal -std=metal3.1 -mmacosx-version-min=14.0 \
  -fno-fast-math -Wall -Wextra -Werror -I. -c cluster-test.metal -o "$p/cluster.air"
xcrun -sdk macosx metallib "$p/cluster.air" -o "$p/cluster.metallib"
xcrun -sdk macosx clang++ -std=c++20 -O3 -ffp-contract=off -fobjc-arc \
  -mmacosx-version-min=14.0 -Wall -Wextra -Werror -I. -framework Foundation \
  -framework Metal cluster-test.mm -o "$p/cluster-test"
"$p/cluster-test" --cpu
MTL_DEBUG_LAYER=1 "$p/cluster-test" "$p/cluster.metallib"
MTL_DEBUG_LAYER=1 "$p/cluster-test" "$p/cluster.metallib" --swarm > "$p/swarm.csv"
```

時間測定は他の GPU 処理と同時に走らせず、検査と分ける。`tetra` は同一の初期配置を毎回復元する。ほかはグループ補正で次時刻へ進める。四方式それぞれに同一入力を渡し、予熱後は順番を巡回する。所要時間の単位は ms。単体試験の GPU 時間は流体や描画の所要時間を含まない。

```sh
p=build/cluster
for mode in ordered shuffled cluster tetra; do
    n=1000000
    if [ "$mode" = tetra ]; then n=2097152; fi
    "$p/cluster-test" "$p/cluster.metallib" --bench "$n" 64 "$mode" \
      >"$p/$mode.csv" 2>"$p/$mode.log"
    cat "$p/$mode.log"
done
```

## 付録　保存値の区間検査

`--trace` は既存ファイルを上書きしない。再試験では新規ファイル名を用いる。出力 CSV の `lo,hi` は収支残差の上下限、`delta_lo,delta_hi` は補正後と既定の更新後の運動エネルギー差の上下限である。`split_defect` と `gain_defect` は単独仕事の分解と多体散逸の減少量に関する等式の格納値での残差である。これら 6 列は `den` を共通分母に持つ整数分子として出力する。

```sh
set -eu
p=build/cluster
awk '/^```python$/{p=1;next} /^```$/{p=0} p' CLUSTER.md > "$p/verify_trace.py"
MTL_DEBUG_LAYER=1 "$p/cluster-test" "$p/cluster.metallib" --trace "$p/verified.bin"
python3 -B "$p/verify_trace.py" "$p/verified.bin" > "$p/verified.csv"
```

<details>
<summary>Python 3.10 以降の検査コード</summary>

```python
"""Exact integer audit of a cluster-test --trace file. Python 3.10+."""
import csv
from fractions import Fraction as F
from math import isfinite, ldexp
import struct
import sys

M = 1 << 149
P = 10**20
PI = 314159265358979323846
DEN = M * P

def check(ok, message):
    if not ok:
        raise ValueError(message)

def block(f, n):
    data = f.read(n)
    check(len(data) == n, 'short record')
    return data

def fixed(x):
    check(isfinite(x), 'nonfinite float')
    n = int(ldexp(x, 149))
    check(ldexp(n, -149) == x, 'not on binary32 lattice')
    return n

def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

def kinetic(g):
    """K/pi = num/den. All incoming integers are 2^149 times the value."""
    a, rho, c = g[3], g[7], g[11]
    u,n,l = g[4:7],g[8:11],g[12:15]
    A,C,N = a*a,c*c,dot(n,n)
    U,L,J = dot(u,u),dot(l,l),dot(n,l)
    check(a > 0 and c > 0 and rho > 0 and N > 0, 'singular mass or inertia')
    num = rho*c*(2*A*(A+C)*N*U + M*M*(10*A*N*L + 5*(C-A)*J*J))
    den = 3*M**6*(A+C)*N
    check(num >= 0, 'negative kinetic energy')
    return num,den

def direct(g):
    """Independent check via axial and transverse specific momenta."""
    h = [F(x,M) for x in g]
    a,rho,c = h[3],h[7],h[11]
    u,n,l = h[4:7],h[8:11],h[12:15]
    axial = dot(n,l)**2 / dot(n,n)
    omega = axial/(2*a*a/5) + (dot(l,l)-axial)/((a*a+c*c)/5)
    return F(2,3)*rho*a*a*c*(dot(u,u)+omega)

def change(new, old):
    lo,hi = 0,0
    for (x,y),(u,v) in zip(new,old):
        a,b = M*(x*v-u*y), y*v
        lo += a//b
        hi -= (-a)//b
    check(0 <= hi-lo <= len(new), 'outward rounding')
    return (lo*(PI if lo>=0 else PI+1), hi*(PI+1 if hi>0 else PI))

def sign(lo,hi):
    return '+' if lo>0 else '-' if hi<0 else '0' if lo==hi==0 else '?'

def inspect(path):
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('id case n grouped beta e walls den lo hi delta_lo delta_hi split_defect gain_defect'.split())
    counts = {s:0 for s in '+-0?'}
    size = index = peak = width = total = 0
    negative_d = negative_f = wrong = 0
    with open(path,'rb') as file:
        check(block(file,8) == b'KACBODY1', 'header')
        while True:
            n,m,grouped,walls = struct.unpack('<4I',block(file,16))
            if n == 0:
                check(m==index==289 and not grouped and not walls and not file.read(1), 'trailer')
                break
            check(1 <= n <= 512 and 0 < m < 256 and grouped in (0,1), 'record shape')
            h,mu,e,beta,*box = struct.unpack('<8f',block(file,32))
            check(h>0 and mu>=0 and 0<=e<=1 and 0<=beta<=1 and min(box)>0, 'law')
            label = block(file,m).decode('ascii')
            states = []
            metadata = []
            for j in range(3):
                a = []
                for k,g in enumerate(struct.iter_unpack('<16f',block(file,n*64))):
                    z = tuple(map(fixed,g))
                    if not j:
                        metadata.append(z[3::4])
                    else:
                        check(z[3::4]==metadata[k], 'material changed')
                    a.append(kinetic(z))
                    if k==0:
                        check(F(*a[-1]) == direct(z), 'inertia mismatch')
                states.append(a)
            start,degree,end = states
            terms = [0]*12
            for row in struct.iter_unpack('<12f',block(file,n*48)):
                for k,x in enumerate(row):
                    terms[k] += fixed(x)
            D0,D,R,Ft,C,H,_,_,W0,W,G,Q = terms
            lo,hi = change(end,start)
            model = P*(C-H-D-R-Ft)
            lo -= model
            hi -= model
            d0,d1 = change(end,degree)
            split = P*(W+R+Ft-C)
            gain = P*(D0-D-G-Q)
            check(lo<=hi and d0<=d1, 'bad interval')
            # Use a lower bound on 1 J + K_in + K_out in the denominator.
            scale = DEN+PI*sum(M*x//y for energy in (start,end) for x,y in energy)
            magnitude = max(abs(lo),abs(hi))
            check(500000*max(magnitude,abs(split),abs(gain))<=scale, 'residual >= 2 ppm')
            counts[sign(lo,hi)] += 1
            negative_d += D<0
            negative_f += Ft<0
            if label=='sweep':
                want = '+' if 5*fixed(e)>M else '-'
                if sign(d0,d1)!=want:
                    print(f'coefficient={e!r} model={want} stored={sign(d0,d1)}',file=sys.stderr)
                    wrong += 1
            peak = max(peak,magnitude)
            width = max(width,hi-lo)
            total += magnitude
            size += n
            index += 1
            out.writerow([index,label,n,grouped,beta,e,walls,DEN,lo,hi,d0,d1,split,gain])
    print(f'records={index} bodies={size} residual={counts} D_negative={negative_d} '
          f'friction_negative={negative_f} sweep_disagree={wrong}',file=sys.stderr)
    print(f'max_abs≈{peak/DEN:.12g} max_width≈{width/DEN:.12g} sum_abs≤{total}/{DEN}',file=sys.stderr)

if __name__=='__main__':
    inspect(sys.argv[1])
```

</details>

## 付録　Lean 4 の検査

Lean 4.19.0、mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` を使った。下の 22 定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` のみ。検査済みの mathlib を持つ Lake プロジェクトを `MATHLIB_PROJECT` に指定する。

```sh
set -eu
mkdir -p build/cluster
src="$PWD/build/cluster/ClusterEnergy.lean"
awk '/^```lean$/{p=1;next} /^```$/{p=0} p' CLUSTER.md > "$src"
test -s "$src"
driver="$PWD/../research/proofs/mathdeps.py"
dst="$PWD/build/cluster/mathlib-shadow"
(cd "$MATHLIB_PROJECT" && lake env python3 -B "$driver" "$dst" Mathlib.Data.Real.Pi.Bounds)
(cd "$MATHLIB_PROJECT" && lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; lean --trust=0 -DwarningAsError=true "$2"' -- "$dst" "$src")
```

- `decomposition`、`gain`、`local_bounds` は第 3 節の分解と二つの総和条件からの上下限を、有限個の実数成分について証明する。物体ごとの運動エネルギーを慣性の主軸方向で平方和に直した各成分を一行とする。行の長さの差は重みゼロで埋められる。孤立点は計算から取り除ける。
- `root_exact`、`best`、`edge_root`、`line` は二次式と制限付き根の選択を、`cone`、`slack`、`isolated` は非負性と単独更新を証明する。`best` の仮定は $a>0,c>0$。退化時の選択は第 2 節に記した。
- `work_guard` と `tetrahedron` は法線仕事の符号条件、正四面体での係数を与えた後のエネルギー差としきい値を証明する。物体の位置や表面から係数を得る過程、形状判定、対象辺の選択とグラフ探索の実装、丸め誤差、連成方程式の安定性はこの Lean 検査の範囲外である。

- `incidence`、`edge_safe`、`edge_system` は辺ごとの判定から有限行列全体への移行を示す。`all_caps`、`group_system` は退化時も含めた成分の最適性、`reaction` は共通の作用点での反作用、`work_total` は二体仕事の上限を検査する。
- `stored_sign` は第 4 節の保存値の符号、`pi_window` と `ledger_window` は粒子ごとに与えられた上下限から運動エネルギー収支の区間を得る手順を示す。ファイルの読み出しや Python の整数演算自体を形式化したものではない。

<details>
<summary>Lean の定理と証明</summary>

```lean
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Kasumi.ClusterEnergy
variable {I J : Type*}

def C (p d : ℝ) := 2*p*d-d^2
def V (p d r : ℝ) := (d-p)^2+(r-1)*p^2
def margin (p d r T t : ℝ) :=
  (1-T^2)*V p d r - t*((1+T)*C p d - T*d^2 + t*d^2)

def avg (s : Finset J) (w d : J → ℝ) := ∑ j ∈ s, w j*d j
def base (s : Finset J) (w d : J → ℝ) :=
  (∑ j ∈ s, w j*(d j)^2) - (avg s w d)^2
def after (s : Finset J) (w d t : J → ℝ) :=
  (∑ j ∈ s, w j*(1+t j)*(d j)^2) -
    (avg s w d + avg s w (fun j => t j*d j))^2

theorem slack (s : Finset J) (w d : J → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hs : ∑ j ∈ s, w j ≤ 1) :
    0 ≤ base s w d := by
  let p := avg s w d
  have hn : 0 ≤ ∑ j ∈ s, w j*(d j-p)^2 :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (sq_nonneg _)
  have h : (∑ j ∈ s, w j*(d j-p)^2) =
      (∑ j ∈ s, w j*(d j)^2) - p*(2*p) + (∑ j ∈ s, w j)*p^2 := by
    calc
      _ = ∑ j ∈ s, (w j*(d j)^2 - w j*d j*(2*p) + w j*p^2) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul]
        rfl
  change 0 ≤ _ - p^2
  nlinarith only [hn, h, mul_le_mul_of_nonneg_right hs (sq_nonneg p)]

theorem decomposition (s : Finset J) (w r d t : J → ℝ) (T : ℝ)
    (hr : ∑ j ∈ s, w j*r j = 1) :
    after s w d t =
    (∑ j ∈ s, w j*margin (avg s w d) (d j) (r j) T (t j)) +
      base s w (fun j => (T-t j)*d j) := by
  let p := avg s w d
  let z := avg s w (fun j => t j*d j)
  have hz : avg s w (fun j => (T-t j)*d j) = T*p-z := by
    unfold avg
    simp only [p,z,avg,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  have point : (∑ j ∈ s, w j*(1+t j)*(d j)^2) =
      (∑ j ∈ s, w j*margin p (d j) (r j) T (t j)) +
      (∑ j ∈ s, w j*((T-t j)*d j)^2) +
      p*((1-T^2)*2*p) - (1-T^2)*p^2 + z*(2*(1+T)*p) := by
    calc
      _ = ∑ j ∈ s, (w j*margin p (d j) (r j) T (t j) +
          w j*((T-t j)*d j)^2 + w j*d j*((1-T^2)*2*p) -
          w j*r j*((1-T^2)*p^2) + w j*(t j*d j)*(2*(1+T)*p)) := by
        apply Finset.sum_congr rfl
        intros
        unfold margin V C
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hr,one_mul]
        rfl
  unfold after base
  rw [point,hz]
  change _ - (p+z)^2 = _ + (_ - (T*p-z)^2)
  unfold p z
  ring

theorem gain (s : Finset J) (w d t : J → ℝ) :
    base s w d - after s w d t =
    (∑ j ∈ s, w j*t j*C (avg s w d) (d j)) +
      (avg s w (fun j => t j*d j))^2 := by
  let p := avg s w d
  let z := avg s w (fun j => t j*d j)
  have h : (∑ j ∈ s, w j*t j*C p (d j)) =
      z*(2*p) - (∑ j ∈ s, w j*(1+t j)*(d j)^2) +
      (∑ j ∈ s, w j*(d j)^2) := by
    simp only [z,avg,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    unfold C
    ring
  unfold base after
  rw [h]
  unfold p z
  ring

theorem local_bounds (rows : Finset I) (s : Finset J) (w r d t : I → J → ℝ) (T : I → ℝ)
    (hw : ∀ i ∈ rows, ∀ j ∈ s, 0 ≤ w i j)
    (hs : ∀ i ∈ rows, ∑ j ∈ s, w i j ≤ 1)
    (hr : ∀ i ∈ rows, ∑ j ∈ s, w i j*r i j = 1)
    (hm : 0 ≤ ∑ i ∈ rows, ∑ j ∈ s,
      w i j*margin (avg s (w i) (d i)) (d i j) (r i j) (T i) (t i j))
    (hc : 0 ≤ ∑ i ∈ rows, ∑ j ∈ s, w i j*t i j*C (avg s (w i) (d i)) (d i j)) :
    0 ≤ ∑ i ∈ rows, after s (w i) (d i) (t i) ∧
    ∑ i ∈ rows, after s (w i) (d i) (t i) ≤ ∑ i ∈ rows, base s (w i) (d i) := by
  constructor
  · apply hm.trans
    apply Finset.sum_le_sum
    intro i hi
    rw [decomposition s (w i) (r i) (d i) (t i) (T i) (hr i hi)]
    exact le_add_of_nonneg_right (slack _ _ _ (hw i hi) (hs i hi))
  · rw [← sub_nonneg,← Finset.sum_sub_distrib]
    apply hc.trans
    apply Finset.sum_le_sum
    intro i _
    rw [gain]
    exact le_add_of_nonneg_right (sq_nonneg _)

def root (a b c : ℝ) := (Real.sqrt (b^2+4*a*c)-b)/(2*a)

theorem root_exact (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    0 < root a b c ∧ root a b c * (a*root a b c+b) = c := by
  have hp : 0 < a*c := mul_pos ha hc
  have hs := Real.sq_sqrt (show 0 ≤ b^2+4*a*c by nlinarith only [sq_nonneg b,hp])
  have ht : b < Real.sqrt (b^2+4*a*c) := by
    by_contra! h
    have h₀ := Real.sqrt_nonneg (b^2+4*a*c)
    nlinarith only [hs,hp,mul_nonneg (sub_nonneg.mpr h) (add_nonneg (h₀.trans h) h₀)]
  constructor
  · exact div_pos (sub_pos.mpr ht) (by linarith only [ha])
  · unfold root
    field_simp
    nlinarith only [congrArg (fun v => a*v) hs]

def gainAt (a b t : ℝ) := t*(a*t+b)
def pick (a b c cap : ℝ) :=
  if 0 < a ∧ 0 < c ∧ 0 < a*cap+b then min cap (root a b c) else 0

theorem best (a b c cap : ℝ) (ha : 0 < a) (hc : 0 < c) (hm : 0 ≤ cap) :
    let u := pick a b c cap
    0 ≤ u ∧ u ≤ cap ∧ 0 ≤ c-gainAt a b u ∧ c-gainAt a b u ≤ c ∧
    ∀ x, 0 ≤ x → x ≤ cap → 0 ≤ c-gainAt a b x → c-gainAt a b u ≤ c-gainAt a b x := by
  obtain ⟨hp,he⟩ := root_exact a b c ha hc
  simp only [pick,gainAt]
  split
  · rename_i h
    rcases le_total cap (root a b c) with hm₁|hm₁
    · rw [min_eq_left hm₁]
      have hl : ∀ x y, x ≤ y → 0 ≤ y → 0 ≤ a*x+b →
          x*(a*x+b) ≤ y*(a*y+b) := by
        intro x y hxy hy hn
        exact mul_le_mul hxy (by linarith only [mul_le_mul_of_nonneg_left hxy ha.le]) hn hy
      have hcap := mul_nonneg hm h.2.2.le
      refine ⟨hm,le_rfl,sub_nonneg.mpr ((hl _ _ hm₁ hp.le h.2.2.le).trans he.le),
        sub_le_self _ hcap,?_⟩
      intro x hx hx₁ _
      apply sub_le_sub_left
      rcases le_total 0 (a*x+b) with h₁|h₁
      · exact hl _ _ hx₁ hm h₁
      · exact (mul_nonpos_of_nonneg_of_nonpos hx h₁).trans hcap
    · rw [min_eq_right hm₁,he,sub_self]
      exact ⟨hp.le,hm₁,le_rfl,hc.le,fun _ _ _ h => h⟩
  · rename_i h
    have ht : a*cap+b ≤ 0 := le_of_not_gt (fun e => h ⟨ha,hc,e⟩)
    simp only [zero_mul,sub_zero]
    refine ⟨le_rfl,hm,hc.le,le_rfl,?_⟩
    intro x hx hm₁ _
    have hn : a*x+b ≤ 0 := by linarith only [ht,mul_le_mul_of_nonneg_left hm₁ ha.le]
    exact (le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hx hn)

theorem cone (p d r : ℝ) (hr : 1 ≤ r) : 0 ≤ V p d r := by
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))

theorem edge_root (a b c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    let t := min 1 (root a b c)
    0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ c-t*(a*t+b) := by
  have hR : 0 ≤ root a b c ∧ root a b c*(a*root a b c+b) = c := by
    rcases hc.eq_or_lt with hz|hp
    · subst c
      unfold root
      rw [mul_zero,add_zero,Real.sqrt_sq_eq_abs]
      constructor
      · exact div_nonneg (sub_nonneg.mpr (le_abs_self b)) (by linarith)
      · rcases le_total 0 b with hb|hb
        · simp [abs_of_nonneg hb]
        · rw [abs_of_nonpos hb]
          field_simp
          ring
    · exact ⟨(root_exact a b c ha hp).1.le,(root_exact a b c ha hp).2⟩
  dsimp only
  refine ⟨le_min zero_le_one hR.1,min_le_left _ _,?_⟩
  rcases le_total (root a b c) 1 with h|h
  · rw [min_eq_right h,hR.2,sub_self]
  · rw [min_eq_left h]
    have h₀ : 0 ≤ a*root a b c+b := by
      by_contra! h₁
      have := mul_neg_of_pos_of_neg (zero_lt_one.trans_le h) h₁
      linarith only [this,hR.2,hc]
    nlinarith only [hR.2,mul_nonneg (sub_nonneg.mpr h) (add_nonneg h₀ ha.le)]

theorem line (p z A E t : ℝ) :
    A+t*E-(p+t*z)^2 = (A-p^2)-gainAt (z^2) (2*p*z-E) t := by
  unfold gainAt
  ring

theorem isolated (k d : ℝ) (hd : 1 ≤ d) :
    let s := 1+(d-1)
    s*(k^2/d)-(s*(k/d))^2 = 0 := by
  have hd₀ : d ≠ 0 := by linarith
  dsimp only
  field_simp

theorem work_guard (g e b : ℝ) (hg : g ≤ 0) (he : 0 ≤ e)
    (hb : 0 ≤ b) (ok : b ≤ (1-e)*(-g)) :
    (b-e*g)^2-g^2 ≤ 0 := by
  have hl : 0 ≤ b-e*g := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos he hg).trans hb)
  have hu : b-e*g ≤ -g := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (neg_nonneg.mpr hg) hl)]

theorem tetrahedron (e : ℝ) (he : 0 ≤ e) :
    let A := 2/3*(1+e)^2
    let B := 4/9*(1+e)^2
    let W := -(2/3)*(1-e^2)
    (A-B) - gainAt B (2*B-A) (1/2) = 0 ∧
    1+W-(A-B) = ((1-2*e)/3)^2 ∧
    1+3/2*W = e^2 ∧
    (1+W-(A-B) < 1+3/2*W ↔ 1/5 < e) := by
  dsimp only [gainAt]
  refine ⟨by ring,by ring,by ring,?_⟩
  have hp : 0 < 5*(1+e)/9 := by linarith
  have hq : 1+3/2*(-(2/3)*(1-e^2)) -
      (1+(-(2/3)*(1-e^2))-(2/3*(1+e)^2-4/9*(1+e)^2)) =
      5*(1+e)/9*(e-1/5) := by ring
  rw [← sub_pos,hq,mul_pos_iff_of_pos_left hp,sub_pos]

theorem incidence (s : Finset J) (den : J → ℝ)
    (hs : 0 < (s.card:ℝ)) (hd : ∀ j ∈ s, (s.card:ℝ) ≤ den j) :
    (∑ j ∈ s, 1/den j) ≤ 1 ∧
    (∑ j ∈ s, 1/den j*(den j/s.card)) = 1 := by
  have ht : (∑ _j ∈ s, 1/(s.card:ℝ)) = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    field_simp
  constructor
  · exact (Finset.sum_le_sum (fun j hj =>
      one_div_le_one_div_of_le hs (hd j hj))).trans ht.le
  · refine Eq.trans (Finset.sum_congr rfl ?_) ht
    intro j hj
    have hp := hs.trans_le (hd j hj)
    field_simp

def edge (enabled : Bool) (a b c g : ℝ) :=
  if enabled ∧ 0 < a ∧ 0 ≤ g then min 1 (root a b c) else 0

theorem edge_safe (enabled : Bool) (a b c g : ℝ) (hc : 0 ≤ c) :
    let t := edge enabled a b c g
    0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t*g ∧ 0 ≤ c-t*(a*t+b) := by
  simp only [edge]
  split
  · rename_i h
    obtain ⟨h₀,h₁,h₂⟩ := edge_root a b c h.2.1 hc
    exact ⟨h₀,h₁,mul_nonneg h₀ h.2.2,h₂⟩
  · simp [hc]

def qEdge (rows : Finset I) (w d : I → J → ℝ) (j : J) :=
  ∑ i ∈ rows, w i j*(d i j)^2
def bEdge (rows : Finset I) (s : Finset J) (w d : I → J → ℝ) (T : I → ℝ) (j : J) :=
  ∑ i ∈ rows, w i j*((1+T i)*C (avg s (w i) (d i)) (d i j) - T i*(d i j)^2)
def cEdge (rows : Finset I) (s : Finset J) (w r d : I → J → ℝ) (T : I → ℝ) (j : J) :=
  ∑ i ∈ rows, w i j*((1-(T i)^2)*V (avg s (w i) (d i)) (d i j) (r i j))
def gEdge (rows : Finset I) (s : Finset J) (w d : I → J → ℝ) (j : J) :=
  ∑ i ∈ rows, w i j*C (avg s (w i) (d i)) (d i j)

theorem edge_system (rows : Finset I) (s : Finset J)
    (w r d : I → J → ℝ) (T : I → ℝ) (enabled : J → Bool)
    (hw : ∀ i ∈ rows, ∀ j ∈ s, 0 ≤ w i j)
    (hs : ∀ i ∈ rows, ∑ j ∈ s, w i j ≤ 1)
    (hr : ∀ i ∈ rows, ∑ j ∈ s, w i j*r i j = 1)
    (hm : ∀ i ∈ rows, ∀ j ∈ s, 1 ≤ r i j)
    (ht : ∀ i ∈ rows, (T i)^2 ≤ 1) :
    let t := fun j => edge (enabled j) (qEdge rows w d j) (bEdge rows s w d T j)
      (cEdge rows s w r d T j) (gEdge rows s w d j)
    0 ≤ ∑ i ∈ rows, after s (w i) (d i) t ∧
    ∑ i ∈ rows, after s (w i) (d i) t ≤ ∑ i ∈ rows, base s (w i) (d i) := by
  intro t
  have hc (j : J) (hj : j ∈ s) : 0 ≤ cEdge rows s w r d T j := by
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi j hj)
      (mul_nonneg (sub_nonneg.mpr (ht i hi)) (cone _ _ _ (hm i hi j hj)))
  have h (j : J) (hj : j ∈ s) := edge_safe (enabled j) (qEdge rows w d j)
    (bEdge rows s w d T j) _ (gEdge rows s w d j) (hc j hj)
  apply local_bounds rows s w r d (fun _ => t) T hw hs hr
  · rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro j hj
    refine (h j hj).2.2.2.trans (le_of_eq ?_)
    change cEdge _ _ _ _ _ _ j - t j*(qEdge _ _ _ j*t j+bEdge _ _ _ _ _ j) = _
    simp only [cEdge,qEdge,bEdge,Finset.sum_mul,← Finset.sum_add_distrib,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    unfold margin
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro j hj
    refine (h j hj).2.2.1.trans (le_of_eq ?_)
    change t j*gEdge _ _ _ _ j = _
    rw [gEdge,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

theorem stored_sign (factor : ℝ) (hl : 0 ≤ factor) :
    let r : ℝ := 3355443/16777216
    let old : ℝ := 12*(3034317/33554432)^2 + 6*factor*
      ((1749811/36028797018963968)^2+(5747507/36028797018963968)^2)
    let new : ℝ := 12*(1517159/16777216)^2 + 6*factor*
      ((13133417/72057594037927936)^2+(14706281/72057594037927936)^2)
    r^2 < ((1-2*r)/3)^2 ∧ old < new := by
  dsimp only
  constructor
  · norm_num
  · apply add_lt_add_of_lt_of_le
    · norm_num
    · exact mul_le_mul_of_nonneg_left (by norm_num) (by linarith)

theorem reaction (x y u v dx dy fx fy w : ℝ) :
    w*fx + w*(-fx) = 0 ∧
    (x*(w*fy)-y*(w*fx) + ((dx-x)*(w*fy)-(dy-y)*(w*fx))) +
    (u*(-w*fy)-v*(-w*fx) + ((dx-u)*(-w*fy)-(dy-v)*(-w*fx))) = 0 := by
  constructor <;> ring

theorem all_caps (a b c cap : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hm : 0 ≤ cap)
    (hz : a=0 → b ≤ 0) :
    let u := pick a b c cap
    0 ≤ u ∧ u ≤ cap ∧ 0 ≤ c-gainAt a b u ∧ c-gainAt a b u ≤ c ∧
    ∀ x, 0 ≤ x → x ≤ cap → 0 ≤ c-gainAt a b x → c-gainAt a b u ≤ c-gainAt a b x := by
  rcases hc.eq_or_lt with h|hc
  · subst c
    simp [pick,gainAt,hm]
  rcases ha.eq_or_lt with h|ha
  · have hb := hz h.symm
    subst a
    simp only [pick,lt_self_iff_false,false_and,if_false,gainAt,zero_mul,zero_add,sub_zero]
    refine ⟨le_rfl,hm,hc.le,le_rfl,?_⟩
    intro x hx _ _
    exact (le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hx hb)
  exact best a b c cap ha hc hm

theorem group_system (rows : Finset I) (A p E z : I → ℝ) (cap : ℝ)
    (ha : ∀ i ∈ rows, (p i)^2 ≤ A i) (he : ∀ i ∈ rows, 0 ≤ E i)
    (hm : 0 ≤ cap) :
    let a := ∑ i ∈ rows, (z i)^2
    let b := ∑ i ∈ rows, (2*p i*z i-E i)
    let c := ∑ i ∈ rows, (A i-(p i)^2)
    let F := fun t : ℝ => ∑ i ∈ rows, (A i+t*E i-(p i+t*z i)^2)
    let t := pick a b c cap
    0 ≤ t ∧ t ≤ cap ∧ 0 ≤ F t ∧ F t ≤ c ∧
    ∀ x, 0 ≤ x → x ≤ cap → 0 ≤ F x → F t ≤ F x := by
  intro a b c F t
  have h (x : ℝ) : F x = c-gainAt a b x := by
    simp only [F,c,a,b,gainAt,Finset.sum_mul,← Finset.sum_add_distrib,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  have hn : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : 0 ≤ c := Finset.sum_nonneg fun i hi => sub_nonneg.mpr (ha i hi)
  have hz : a=0 → b ≤ 0 := by
    intro h₀
    apply Finset.sum_nonpos
    intro i hi
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (j : I) (_ : j ∈ rows) => sq_nonneg (z j))).mp h₀ i hi
    have hv : z i = 0 := by nlinarith only [h₁]
    simpa only [hv,mul_zero,zero_sub,neg_nonpos] using he i hi
  simp only [h]
  exact all_caps a b c cap hn hc hm hz

theorem work_total (s : Finset J) (w t W : J → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (ht : ∀ j ∈ s, 0 ≤ t j)
    (hg : ∀ j ∈ s, t j ≠ 0 → W j ≤ 0) :
    (∑ j ∈ s, w j*(1+t j)*W j) ≤ ∑ j ∈ s, w j*W j := by
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : t j = 0
  · simp [h]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hw j hj) (ht j hj)) (hg j hj h)]

def piFloor : ℝ := 314159265358979323846/100000000000000000000
def piCeil : ℝ := 314159265358979323847/100000000000000000000
def loPi (x : ℝ) := if 0 ≤ x then x*piFloor else x*piCeil
def hiPi (x : ℝ) := if 0 < x then x*piCeil else x*piFloor

theorem pi_window (l q h : ℝ) (hl : l ≤ q) (hh : q ≤ h) :
    loPi l ≤ Real.pi*q ∧ Real.pi*q ≤ hiPi h := by
  have plo : piFloor ≤ Real.pi := by
    exact le_trans (by norm_num [piFloor]) Real.pi_gt_d20.le
  have phi : Real.pi ≤ piCeil := by
    exact le_trans Real.pi_lt_d20.le (by norm_num [piCeil])
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl Real.pi_pos.le)
    rw [mul_comm Real.pi]
    unfold loPi
    split
    · exact mul_le_mul_of_nonneg_left plo (by assumption)
    · exact mul_le_mul_of_nonpos_left phi (le_of_not_ge (by assumption))
  · refine le_trans (mul_le_mul_of_nonneg_left hh Real.pi_pos.le) ?_
    rw [mul_comm Real.pi]
    unfold hiPi
    split
    · exact mul_le_mul_of_nonneg_left phi (le_of_lt (by assumption))
    · exact mul_le_mul_of_nonpos_left plo (le_of_not_gt (by assumption))

theorem ledger_window (rows : Finset I) (l q h : I → ℝ) (W : ℝ)
    (hl : ∀ i ∈ rows, l i ≤ q i) (hh : ∀ i ∈ rows, q i ≤ h i) :
    loPi (∑ i ∈ rows, l i)-W ≤ Real.pi*(∑ i ∈ rows, q i)-W ∧
    Real.pi*(∑ i ∈ rows, q i)-W ≤ hiPi (∑ i ∈ rows, h i)-W := by
  obtain ⟨a,b⟩ := pi_window _ _ _ (Finset.sum_le_sum hl) (Finset.sum_le_sum hh)
  exact ⟨sub_le_sub_right a W,sub_le_sub_right b W⟩

end Kasumi.ClusterEnergy
#print axioms Kasumi.ClusterEnergy.slack
#print axioms Kasumi.ClusterEnergy.decomposition
#print axioms Kasumi.ClusterEnergy.gain
#print axioms Kasumi.ClusterEnergy.local_bounds
#print axioms Kasumi.ClusterEnergy.root_exact
#print axioms Kasumi.ClusterEnergy.best
#print axioms Kasumi.ClusterEnergy.cone
#print axioms Kasumi.ClusterEnergy.edge_root
#print axioms Kasumi.ClusterEnergy.line
#print axioms Kasumi.ClusterEnergy.isolated
#print axioms Kasumi.ClusterEnergy.work_guard
#print axioms Kasumi.ClusterEnergy.tetrahedron
#print axioms Kasumi.ClusterEnergy.incidence
#print axioms Kasumi.ClusterEnergy.edge_safe
#print axioms Kasumi.ClusterEnergy.edge_system
#print axioms Kasumi.ClusterEnergy.stored_sign
#print axioms Kasumi.ClusterEnergy.reaction
#print axioms Kasumi.ClusterEnergy.all_caps
#print axioms Kasumi.ClusterEnergy.group_system
#print axioms Kasumi.ClusterEnergy.work_total
#print axioms Kasumi.ClusterEnergy.pi_window
#print axioms Kasumi.ClusterEnergy.ledger_window
```

</details>
