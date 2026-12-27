# 14　正定値でも圧力補正が止まる条件と、共通のクリロフ解法

[英語論文](../../output/pdf/scaled-pressure.pdf) · [原稿](../../papers/scaled-pressure.typ) · [定理と Lean の対応](claims.tsv) · [監査対象](roots.txt) · [カーネル再検査](audit.txt) · [80セルの実行例と全データ](../../examples/scaled-pressure/README.md) · [第11稿](../pressure-correction/README.md)

**圧力の解は一意なのに、定数成分を先に消す式の分母だけがゼロになる。** 第11稿の固定帯解法にこの現象が起こる条件を特定した。補助解の定数成分だけを動かせば、要求した分母の下限を守れる。さらに、この失敗を生む方向を使って、元の圧力方程式を満たすまでのクリロフ探索の次元上限を一つ下げられる。

三次元の極周辺84条件で、元の方式は45件、修正した5方式はそれぞれ84件に合格した。別の111入力では、既定の `half` が元の圧力と保存面流束を全件でビット単位まで再現した。準備処理の時間比は中央値1.7903倍、圧力段全体の比は1.0026倍だった。圧力段は6巡中2巡で遅くなり、安定した全体高速化は確認できていない。

| 結果 | 適用範囲 |
|---|---|
| [極の位置と符号](../../proofs/formal/BandPivotPole.lean) | 両端が基準に一致する三層の、横断面で一定なモード |
| [参照マッハ数と材料比の境界](../../proofs/formal/BandPivotThreshold.lean) | 単位時間・単位格子の線形音響圧力段。任意の正の参照マッハ数と正の密度比 |
| [反復途中で補正式を変更しても圧力と界面残差を保つ変換](../../proofs/formal/BandPivotSwitch.lean) | 射影した基準逆作用と定数モードの条件を満たす実線形系 |
| [物理残差での最短回数](../../proofs/formal/BandPivotPhysical.lean)・[共通射影の次元上限](../../proofs/formal/BandPivotGain.lean) | 実数上の再始動なしの探索。反復法の損失を物理残差に適用 |
| [三層で最大1ステップ](../../proofs/formal/BandPivotOneStep.lean) | 元の分母が非正のとき、特定モードの共通射影法で必要な探索方向数。準備・復元・検証は別 |
| [6方式の実測](../../examples/scaled-pressure/data/results.csv) | 帯内が不均質な三次元格子も含む。20反復ごとに再始動する倍精度 GMRES。共通射影法はこの比較に含めない |

## どこで止まるか

帯の外側を消去した圧力方程式を $Sp=b$、定数列を $e$、総和を $m$、圧力の対角尺度を $C$ とする。基準行列 $A$ と界面の写像 $D,T$ に対し $SC=A+DT$ と分ける。$H$ は基準解から先頭断面の平均を引く作用である。$z$ を基準行列が正則なときは $Ae$、特異なときは最後の断面の指示列とし、$\Pi=I-zm/(mz)$ とする。[第3節の二セル例](../../proofs/formal/BandGaugeTest.lean)は、$\Pi AH=\Pi$ が成立しても $AH=\Pi$ が破れることを示す。

$\chi=Se,\ B=m\chi,\ \eta=mSC,\ \alpha=\eta e,\ h=H\chi$ と置く。三層の密度 $(1,r,1)$、貯留 $(a,t,a)$ で $a,r>0,\ t\ge0$ とすると、横断面の1点当たり

$$
h=(0,(t-a)/(3+a),0)^{\mathsf T},\qquad
d=B-\eta h=2a+t-\frac{rt(6+a)(t-a)}{(6+rt)(3+a)}.
$$

任意の $a,r$ に対し、$d=0$ の正の $t_*$ がちょうど一つある。$P=6(3+a)+3ra(4+a)$、$Q=12a(3+a)$ と置けば

$$
t_*=\frac{P+\sqrt{P^2+12rQ}}{6r},\qquad
d=\frac{(t_*-t)(3rt+Q/t_*)}{(3+a)(6+rt)}.
$$

このとき、初期界面値0、右辺 $(1,-2,1)^{\mathsf T}$ なら総和は0だが、消去式 $cd=mb-\eta Hb$ の右辺は正である。したがって実数演算でもこの消去順序が破綻する。基準行列も物理行列も正定値のままである。[実例と形式証明](../../proofs/formal/BandPivotExamples.lean)に入力した数は有理数である。

## マッハ数を上げると、同じ材料で二度失敗する

両端の無次元体積弾性率を1、中央を $1/k$ とし、参照マッハ数 $M>0$ に対して $a=M^2,\ t=ka$ とする。ここでの $M$ は離散化した圧力段の入力パラメータである。格子上の流速から測った局所マッハ数や衝撃波強度とは区別する。

- $0<k\le4$ では全ての正の $M,r$ で $d>0$。
- $k>4$ では [臨界密度比](../../proofs/formal/BandPivotDensity.lean) $r_*=2(k+2)/[k(\sqrt{k-1}-\sqrt{3})^2]$ がある。$r<r_*$ で極はなく、等号で一つの重根、$r>r_*$ で二つの正の根になる。
- $k=16,\ r=1$ なら $M=\sqrt{3}/2$ と $3$ で停止する。$k=13,\ r=10/13$ なら $M=\sqrt{3}$ でゼロに接し、符号反転を探すだけでは検出できない。

[一様な下限](../../proofs/formal/BandPivotInfimum.lean)はさらに厳しい。

$$
\inf_{r,M>0}\frac{d}{B}=\min\left(1,\frac{4-k}{k+2}\right).
$$

例えば $k=4$ ではどの有限の正の入力でも分母は正だが、全入力に共通の正の余裕はない。$k>1$ の下限には $a\to0,\ r=6/(ka^2)$ の組で近づける。$M=0$ では総貯留が消えるので、適合条件 $mb=0$ を確認し、定数の基準を固定して解く。$B$ や $\alpha$ で割らない。

## 元の計算をどこまで残せるか

界面値 $y$ ごとの $v=H(b-Dy)$ をそのまま使い、補助解 $h$ だけを $h_\beta=h-\beta e$ に替える。$B,\alpha>0$ のもと、目標 $d_\beta\ge\gamma B$ に必要な最小の非負移動量と圧力は

$$
\beta_\gamma=\max\left(0,\frac{\gamma B-d}{\alpha}\right),\qquad
d_\beta=d+\alpha\beta,\qquad
c=\frac{mb-\eta v}{d_\beta},\qquad
q=v-ch_\beta,\qquad p=Cq+ce.
$$

三層で $0\le\gamma\le1$ のとき、全ての正の $r,M$ で移動不要となる必要十分条件は $k\le(4-2\gamma)/(1+\gamma)$。$\gamma=1/2$ では $k\le2$ である。これは実数上の式の一致条件で、一般格子でのビット一致を保証しない。[第5節](../../proofs/formal/BandPivotEnvelope.lean)では集計誤差の区間を仮定した最小移動量と、商のずれを元の物理残差へ戻す式も証明した。実測したコードは公称値に対する補正式を採用する。

## 途中の圧力と残差を保存して補正式を切り替える

$w=C^{-1}e,\ \kappa=\ell w,\ u=Tw,\ g=\eta HD$ とする。$\ell$ は先頭断面の平均を取る行。尺度付き平均を取り除く式の界面行列を $R_\infty$ とすると、修正後の行列 $R_\beta$ は

$$
R_\beta=R_\infty\left(I+\frac{ug}{d_\beta}\right),\qquad
gu=\alpha\kappa-d,\qquad
R_\beta u=\frac{\alpha(\beta+\kappa)}{d_\beta}R_\infty u.
$$

右辺も同じ方向 $\xi=R_\infty u$ にだけ変化する。したがって $\beta$ から $\beta'$ に切り替えるとき、どちらの分母も非ゼロで新しい行列が正則なら

$$
c'=\frac{(\beta+\kappa)c}{\beta'+\kappa},\qquad
y'=y+(c-c')u,\qquad q'=q+(c-c')w
$$

とすれば圧力と界面残差を厳密に保存できる。保存対象は現在の反復値である。クリロフ基底全体の再利用や倍精度での無劣化は別の問題になる。[定理4](../../proofs/formal/BandPivotScale.lean)が正則条件、[定理5](../../proofs/formal/BandPivotSwitch.lean)が往復と切替を扱う。補助的な有理数検査の変数 `theta` は論文の $\theta_\beta$ の逆数である。

## 界面残差をゼロにする前に圧力が決まる

$F=\Pi D$ とすると $Sp-b=F(Tq-y)$ が全反復で成立する。界面行列を $R=I+GF$、初期界面残差を $r_0$ と書く。$\operatorname{grade}(L,x)$ は $x,Lx,L^2x,\ldots$ が張る空間の次元である。完全なクリロフ空間上で元の圧力方程式の残差を最小化した場合、初めて圧力を厳密に復元できる回数は

$$
n_p=\operatorname{grade}(I+FG,Fr_0)\le\operatorname{rank}F.
$$

界面残差そのものが初めてゼロになる回数との差は0または1。その差は $r_0$ の巡回部分空間と $\ker F$ の共通部分の次元に一致する。[証明](../../proofs/formal/BandDrop.lean)

さらに $d\le0$、$\alpha,\kappa>0$ なら $Fu\ne0$ が保証される。$j=fF$ を $ju\ne0,\ j\xi\ne0$ となるように選び、$J=I-\xi j/(j\xi)$ とする。$R_\infty=I+G_\infty F$ に対して

$$
\mathcal L=I+JG_\infty FJ,\qquad \operatorname{rank}(FJ)=\operatorname{rank}(F)-1.
$$

この行列を全補正式で共用し、最後に $u$ 方向だけを復元すればよい。[定理7](../../proofs/formal/BandPivotShared.lean)と[定理8](../../proofs/formal/BandPivotVisibility.lean)により、元の圧力残差に対する次元上限が一つ下がる。三層の横断面一定モードでは元の上限が2なので、射影後は最大1方向で足りる。これは上限の改善で、実際の反復数や実行時間が必ず減ることまでは言えない。

### 論文第15節の非ゼロ残差を手元で再現する

$a=3/2,\ r=16,\ t=9,\ b=(2,-2,0)^\mathsf{T}$ として、共通射影法を有理数だけで計算する。以下は Python 標準ライブラリだけで動く独立例である。$j=(1,-1,2)$、共通右辺 $\bar s=(2154,-126,-1140)^\mathsf{T}/2873$、1方向の係数は $17/11$。三つの分母余裕で圧力と残差が同じになることも確認する。

```python
from fractions import Fraction as Q

def plus(x, t, y):
    return tuple(a+t*b for a,b in zip(x,y))

def run(a, r, t):
    a,r,t=map(Q,(a,r,t))
    one=(1,1,1)
    v=(6+a)/(6+r*t)
    theta=(r-1)/(r+1)
    chi=(a,t,a)
    def H(x):
        z=(x[2]-x[0])/(1+a)
        return (0,(x[1]-x[0]+z)/(3+a),z)
    def D(x):
        i,j,k=x
        return (-i+k,i-j+4*k,j+k)
    def T(x):
        i,j,k=x
        return (theta*(i+v*j),-theta*(v*j+k),(1-v)*j)
    def C(x):
        return (x[0],r*v*x[1],x[2])
    def S(x):
        i,j,k=x
        g=2/(1+r)
        return (a*i+g*(i-j), t*j+g*(2*j-i-k), a*k+g*(k-j))
    def eta(x):
        return a*(x[0]+x[2])+t*r*v*x[1]
    def row(x):
        return x[0]-x[1]+2*x[2]
    def F(x):
        return plus(D(x),-sum(D(x))/Q(3),one)
    h=H(chi)
    B=sum(chi)
    alpha=eta(one)
    d=B-eta(h)
    u=T((1,1/(r*v),1))
    axis=T(plus(h,d/alpha,one))
    def J(x):
        return plus(x,-row(x)/row(axis),axis)
    def L(x):
        w=H(D(J(x)))
        return plus(x,1,J(T(plus(w,-eta(w)/alpha,one))))
    b=(2,-2,0)
    hb=H(b)
    s=J(T(plus(hb,-eta(hb)/alpha,one)))
    b1=F(s)
    b2=F(J(L(s)))
    tau=next((p/q for p,q in zip(b1,b2) if q),Q(0))
    y=plus((0,0,0),tau,s)
    assert F(J(plus(s,-1,L(y))))==(0,0,0)
    assert s == tuple(Q(n,2873) for n in (2154,-126,-1140))
    assert tau == Q(17,11)
    for gamma in (Q(1,16), Q(1,2), Q(1)):
        beta=max(0,(gamma*B-d)/alpha)
        denom=d+alpha*beta
        def solve(x):
            v=H(plus(b,-1,D(x)))
            c=(sum(b)-eta(v))/denom
            q=plus(v,-c,plus(h,-beta,one))
            return plus(C(q),c,one),plus(T(q),-1,x)
        ratio=alpha*(1+beta)/denom
        x=plus(J(y),row(solve(J(y))[1])/row(axis)/ratio,u)
        p,res=solve(x)
        assert S(p)==b and p==(Q(11356,9295),-Q(34,169),-Q(136,9295))
        assert res==tuple(Q(n,31603) for n in (-6840,6840,6840))
        assert F(res)==(0,0,0)
        print(gamma, "p", *p, "residual", *res)

run(Q(3,2), 16, 9)
```

ここで残る界面残差は $6840(-1,1,1)^\mathsf{T}/31603$。$D$ を掛けると定数列になり、$\Pi$ で消える。この数値代入は手計算を上のプログラムで照合した例である。[Lean の系12](../../proofs/formal/BandPivotOneStep.lean)では例の値に依存せず、全右辺、全初期値、全ての正の分母余裕に共通する行の存在と探索上限を示した。

## 実測と誤差保証

[実行条件](../../examples/scaled-pressure/data/run.json)と[各巡の時間](../../examples/scaled-pressure/data/times.csv)を添付した。固定した6方式に対し、111入力、線形音響段90入力、二つの極の周辺84条件を測り、計1,710行の記録を得た。極の周辺は42入力に二つの解法を適用したもの。元の方式での失敗39件のうち20件は分母の棄却、19件は3,000反復の上限到達である。合格した計465件については、42系の全格子の有理数消去でも圧力・面流束の誤差上限と仕事の区間を検算した。検算用の厳密解は合否判定や証明書生成に使っていない。

時間を比べたのは111入力だけである。方式の順番を各巡で回し、6方式×6巡で計3,996行を保存した。各巡の時間の総和から、元の方式を各方式で割った比を計算している。準備部分は元の圧力段の約0.47%にすぎない。対象の異なる C-HSMAC や C-ISMAC に対する速度比は得ていない。

[第11稿の検査](../pressure-correction/README.md)を全格子の格納値に適用した。中央貯留12、密度1の80セルを `half` で解くと5反復で、全行残差の上限は $1.374\times10^{-15}$ 未満、圧力エネルギー半ノルムの誤差上限は $2.265\times10^{-15}$ 未満である。保存面流束から求めた圧力仕事は同じ離散系の厳密値より大きい。方式を `scaled` に変えると5反復で符号は逆になった。この符号は圧力仕事の数値誤差を指す。三相流の加熱源や熱力学的エントロピー生成をこの符号だけで特定することはできない。

証明書を表示したときの `beta` は誤差上限を与える二つの補助場の混合係数である。第14稿の分母補正 $\beta$ とは別の量になる。同様に証明書の `denominator` は整数検査用の分母であり、$d_\beta$ を表していない。

### 保存した記録の再検査

以下は `research` で実行する。最初の3行は Python 標準ライブラリのみを使用。証明書の検査と再計算に必要な環境は[実行例](../../examples/scaled-pressure/README.md)を参照。

```sh
x=examples/scaled-pressure
python3 -B "$x/check.py"
python3 -B "$x/algebra.py"
python3 -B "$x/solve.py" --verify "$x/data/example.npz" --controls
```

Lean 4.19.0 と指定された mathlib を用意した環境では、次の手順で定理の対応表と証明を再検査できる。

```sh
python3 -B check_records.py
python3 -B verify.py scaled-pressure
python3 -B typeset.py scaled-pressure
```

5つの根から依存関係をたどると59モジュール、ソースで明示した定理437件を含む。今回追加した圧力関係の45モジュール分の268件と、既存の完全クリロフ空間の5件を[対応表](claims.tsv)に記した。圧力仕事の証明は[第11稿の対応表](../pressure-correction/claims.tsv)にある。上のカーネル再検査は実数の線形写像についての定理を対象とする。C++ 実装、FFT の丸め、三次元の固気液連成偏微分方程式全体の健全性はこの再検査の対象外である。

## 先行研究との関係

牛島・竹村・禰津の[セル境界圧力を用いる予測段](https://doi.org/10.2208/journalam.5.133)と、牛島・奥山・禰津の[三次元コロケート格子での予測・圧力計算](https://doi.org/10.2208/journalam.6.185)は圧力段を位置づける基礎になる。本西・牛島の[三次元マルチグリッド前処理](https://doi.org/10.2208/jscejj.23-15020)は BiCGSTAB の前処理を検討した。青木らの[高低マッハ数流れの解析](https://doi.org/10.2208/jscejam.70.I_289)は衝撃波を含む時間発展を扱う。今回のゼロ分母は第11稿の固定帯解法で確認した現象である。

[低ランク更新](https://doi.org/10.1137/1031049)、[射影と解の復元を組み合わせるクリロフ法](https://doi.org/10.1137/110820713)、[気泡流の圧力に対するデフレーション](https://doi.org/10.1016/j.jcp.2008.07.022)には先行研究がある。今回検討した組合せは、分母が失敗する条件そのものから観測可能な方向を検出し、物理残差の探索上限を一つ下げる点にある。導出・証明・実装・執筆にはAIを利用した。査読前の研究原稿であり、世界初という優先権は未確定である。
