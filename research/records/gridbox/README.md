# 第38稿　熱収支の誤差が打ち消し合っても、増分の符号を決める

**移動する固気液スラブの縮約問題で、空間・時間・反復の3誤差の和が、指定した有理数のしきい値より小さいか、等しいか、大きいかを有限回で判定できます。** 比較用に細かい格子で再計算する必要はありません。入力振幅を $10^{-75}$ だけ変えると、約 $-4.37\times10^{-80}$ だった増分が約 $2.65\times10^{-79}$ に反転する例を、両側とも Lean で検証しました。

[英語論文・全14ページ](../../output/pdf/gridbox.pdf) · [編集用原稿](../../papers/gridbox.typ) · [定理とソースの対応表](claims.tsv) · [検査の入口](roots.txt) · [監査記録](audit.txt)

## 設計判断にどう使えるか

| 確かめたいこと | 手順 | 保証の範囲 |
|---|---|---|
| 符号付き増分 $\Delta$ が許容差 $\pm t$ に収まるか | `probe` を $-t$ と $t$ のそれぞれと比較する | [最初に判定できた段階と大小関係](../../proofs/formal/ImpactGridBoxAdaptive.lean#L22)を検査できる |
| 複数の荷重候補を同じ格子で比較できるか | 時間と格子を固定し、`prepare` を一度実行して振幅だけを替える | [個別に計算した場合と区間の両端が一致](../../proofs/formal/ImpactGridBoxPreparedSpec.lean#L21)する。荷重を変えるときは必要な精度も再確認する |
| 反復を止めた影響がゼロになったか | `damping` をゼロと比較する。大きさも必要なら因数を分けて保持する | [負の符号と相対幅](../../proofs/formal/ImpactGridBoxRelative.lean#L68)を保証できる。表示がゼロでも負の場合がある |
| 報告値の末尾の桁まで正しいか | 丸め単位を正の有理数で指定し、ちょうど中間なら偶数側に丸める | [丸め結果を検査する必要十分条件](../../proofs/formal/ImpactGridBoxRound.lean#L132)がある。負の値や十の位への丸めにも対応する |

許容差判定が対象とするのは指定した格子の量です。たとえば $\Delta$ が小さくても、個々の誤差は互いに打ち消し合っている場合があります。設計上それぞれを抑えたいときは下の3項を分けて見ます。

## 5種類の加熱と3種類の誤差

第36稿の移動スラブを使います。$m\ge1$ を層数、$n\ge1$ を等しい時間区間の個数、$j\ge0$ を各区間の残差修正回数とし、いずれも整数です。継続時間は有理数で $0<T\le100$ とします。一般の評価関数は有理数 $U,C,\nu,k$ を受け取ります。物理例では質量を $\mathcal M$、ドリフトを $W$、せん断の強さを $\alpha$ として $U=\mathcal M W^2$、$C=\mathcal M\alpha^2$ です。粘性係数 $\nu$ と剛性 $k$ は正で、$T\le\nu/k$ などの[材料条件](../../proofs/formal/ImpactAppMaterialInput.lean#L35)が付きます。

$$
h=T/n,\quad b=1/(1+h),\quad r=h/(1+h),\quad \theta=b+r^{j+1},\quad L=1-e^{-2T}.
$$

$$
c=\frac{2h}{e^{2h}-1},\quad B=\frac{1-b^{2n}}L,\quad A=\frac{1-\theta^{2n}}L,
\qquad f=B-c,\quad g=A-B,\quad a=A-c.
$$

$c$ は右端の値で時間積分した場合の係数、$B$ は後退オイラーの式を解き切った場合、$A$ は $j$ 回で反復を止めた場合の係数です。物理的な5項は衝撃波 $H$、相間抵抗 $D=UL$、流体粘性 $F=C\nu T/3$、固体粘性 $S=7C(\nu-kT/2)T/3$、界面すべり $J$ です。離散的な熱収支の読値は [5項に次の3項を加えた和](../../proofs/formal/ImpactSurveyLedger.lean#L49)です。

| 誤差 | 符号付きの値 | この材料条件での限界 |
|---|---|---|
| 空間 $X$ | $-(F/4+S/28)/m^2$ | 負であり、同じ材料・継続時間では層数を2倍にすると絶対値は4分の1 |
| 時間 $Y$ | $fD+(F/4-S/28)/(nm^2)$ | $0<Y\le hD+F/(4nm^2)$ |
| 反復 $Z$ | $gD$ | $-r^jD\le Z<0$ |

物理的な蓄熱変化がゼロのこの実験では、[離散計算の増分](../../proofs/formal/ImpactSurveyEvidence.lean#L28)が3誤差の和と一致します。

$$
\Delta = X+Y+Z=U(1-\theta^{2n}-cL)-\frac{CT}{12m^2}\left(2\nu-\frac{k(T+h)}2\right).
$$

この式に必要なのはモデルの解析的な減衰則と格子・入力条件です。測定した総発熱から5種類の発熱を逆算する方法ではありません。

## 精度保証と停止の仕組み

- **鋭い定数**　$a\ge\beta h/(1+h)^2$ が全格子で成り立つ最大の $\beta$ は、$j=1$ では $-1/2$、$j\ge2$ では $1/2$ です。$j=0$ では有限の一様下限がありません。[有理数の継続時間だけに限ってもこの定数は改善できません。](../../proofs/formal/ImpactGridBoxMeshSharp.lean#L60) $j\ge2$ で全格子に共通して正と分かるのは係数 $a$ です。$\Delta$ は空間誤差などで負になり得ます。
- **任意の格子での絶対幅**　正の有理数 $\epsilon,\eta$ を指定します。`commonBits` 以上の精度で [`certified_grid`](../../proofs/formal/ImpactGridBox.lean#L56) は6係数 $c,B,A,f,g,a$ と $\Delta$ を幅 $\epsilon$ 以下に収め、因数を分けた $g$ の相対幅を $\eta$ 以下に抑えます。$m,n,j$ に上限を置きません。$X,Y,Z$ の個別区間は、論文8.2節で検証済みの部品の不等式から導きます。Lean の比較関数が直接受け付ける対象は上の7量です。
- **ごく小さい反復誤差**　$\theta^{2n}-b^{2n}$ を直接引くと、区間がゼロに触れる場合があります。[差商の積の公式](../../proofs/formal/ImpactGridBoxSecant.lean#L23)を使うと、正の微小因子 $r^{j+1}$ と残りの係数を分けて保持できます。指数が極端に大きくても、厳密なべき乗を展開せずに符号を判断できます。
- **比較の有限停止**　64、128、256、512ビットと精度を倍増します。[有理数と一致する場合](../../proofs/formal/ImpactGridBoxDecisionCase.lean#L22)は、反復ゼロで $A=0$、または $U=0$ で $\Delta$ が既知の有理数になる場合だけです。この2例は最初から幅ゼロです。残りは[超越数であること](../../proofs/formal/ImpactGridBoxSeparation.lean#L41)と区間幅の収束により、どの有理数のしきい値とも有限回で区別できます。必要回数は入力に依存します。論文11節の末尾では、しきい値を自由に選べると、どの有限段階よりも後まで判定を遅らせる例を作れることも示しました。この帰結の Lean での追試を末尾に示します。
## 近い数値を区別する検査例

1. 時間区間が1つで反復1回の場合、$a$ の符号が反転する継続時間は約 $0.353092495895529$ です。前後の差が $10^{-90}$ の2つの有理数で[反転点を挟みました](../../proofs/formal/ImpactGridBoxCrossing.lean#L37)。この精度倍増手順では、両側とも512ビットで初めて符号を判定できます。
2. $(m,n,j)=(4,8,2)$、$T=1/20$、$C=1$、$\nu=2/5$、$k=1/500$ で、[`pivot` とその隣の振幅](../../proofs/formal/ImpactGridBoxStress.lean)を使います。$X=-0.0002083203125$ に対して、$Y$ は約 $0.000210679$、$Z$ は約 $-0.00000235866$ です。この和が冒頭の小さな2値になることを[符号比較](../../proofs/formal/ImpactGridBoxDecisionExamples.lean#L27)と[丸め](../../proofs/formal/ImpactGridBoxRoundExamples.lean#L25)で別々に検査しています。
3. $m=n=j=10^{20}$、$T=10^{-30}$、$U=4$ で絶対幅と相対幅をともに $10^{-96}$ 以下にする十分な共通精度は880ビットです。$g$ の[通常の区間の上端はゼロ](../../proofs/formal/ImpactGridBoxStress.lean#L74)になりますが、[因数に分けた区間の上端は厳密に負](../../proofs/formal/ImpactGridBoxStress.lean#L83)です。小数第96位まで丸めるとゼロになります。論文の918回という[積の回数](../../proofs/formal/ImpactGridBoxCost.lean#L80)は、2種類の二進べき乗計算で上下の丸めを伴う積だけを数えた値です。指数関数、整数の桁数や記憶量は含みません。

こうした検査は、実装で反復を打ち切った影響や、表示の丸めで見失った符号を調べるときに使えます。[指定断面での実験室系のマッハ数](../../proofs/formal/ImpactAppMaterialInput.lean#L75)は任意の非負有理数に設定できます。衝撃波とともに動く系の上流法線マッハ数は1を超えます。一般の三次元流れで衝撃波・渦・自由界面・変形固体が相互作用するときの解の存在、一意性、収束や誤差上限はこの結果の対象外です。入力値そのものの測定不確かさも別に評価する必要があります。

## 再現方法

`research/` を作業場所とし、Python 3.10 以上、Git、Lean 4.19.0 と Lake を使います。mathlib は [`c44e0c8ee63ca166450922a373c7409c5d26b00b`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) に固定しています。初回に依存関係を取得します。同じ版を取得済みのプロジェクトを `MATHLIB_PROJECT` に指定する場合、最初のコマンドは省けます。

```sh
(cd proofs && lake update && lake exe cache get)
python3 -B verify.py gridbox --list
python3 -B verify.py gridbox
python3 -B -c 'from check_records import check, HERE; check(HERE/"records/gridbox")'
```

[`ImpactGridBoxRoundExamples`](../../proofs/formal/ImpactGridBoxRoundExamples.lean) からたどるローカル依存は955モジュールです。名前付きの検査対象は6,451件、生成された宣言を含むカーネルの定理数は11,231件です。[対応表](claims.tsv)は `ImpactGridBox` 系60モジュールの340件、`ImpactBracket` 系7モジュールの99件、前提となる物理・離散化などの76件の計515件を収録しています。前の論文と共有する定理を含みます。`check_records` だけを実行した場合の確認範囲は名前・ソース指紋・監査記録の整合性です。

`verify.py` では Python が検査を進行し、Lean が定理と具体例を検査します。Python 版の数値計算、画面表示、実機の浮動小数点演算の正しさまでは保証しません。英語原稿には [区間演算](https://arxiv.org/abs/0708.3721)、[差商の積の公式](https://arxiv.org/abs/math/0502036)、[正しい丸めのための精度増加と超越性の利用](https://arxiv.org/abs/2612.26963) を含む先行研究9件を記載しています。この組み合わせの優先権は未確認です。

### Lean で2種類の証拠を読む

次の2例は同じ `pivot` を使います。先の `.lt` はゼロより小さいという判定です。後の `.gt` は丸め先の2候補の中点より大きいという判定です。比較対象が違うため両立します。どちらの `3` も段階をゼロから数えた値で、512ビットを表します。

```lean
import ImpactGridBoxRoundExamples
open Kasumi.Impact.Port.GridBox

example : resolve (chamber pivot) .probe 0 = ⟨3, .lt⟩ :=
  (confirms_iff _ _ _ _).mp (by decide +kernel)

example : digits (chamber pivot) .probe 119 =
    -4368143583038263546899368288871735419696 :=
  digits_from ⟨3, .gt⟩ (by decide +kernel)
```

### 論文中の3つの帰結を Lean で個別に確かめる

下の3つの `example` はこの README 内の追試です。`ImpactGridBoxRoundExamples` を読み込んで Lean 4.19.0 の `--trust=0` で確認しました。論文本体の監査記録と515件の対応表には含めていません。

- 8.2節では空間誤差を `x`、時間誤差のせん断の項を `lag` とします。両方とも有理数なので、$x=-(F/4+S/28)/m^2$、$\mathrm{lag}=(F/4-S/28)/(nm^2)$ を代入できます。`Y` は区間に `lag` を足す操作を `-lag` の引き算で表現しています。3区間が同時に各誤差を含むことと、それぞれの幅の上限を示します。
- 11節では1つの超越数の読値を固定し、指定された段階 $k$ までの区間の左端で最大のものを $q$ に取ります。すべての区間が $q$ を含み、真値は $q$ より大きいので、どの段階でもまだ判定できません。正しい大小関係が有限回で決まることと、全しきい値に共通する回数で決まることの違いです。
- 同じ11節で、$U\ne0$ なら増分 $\Delta$ の相対幅も任意の正の有理数 $\rho$ 以下にできます。まずゼロとの比較が決着した区間から、絶対値の正の下限 $d$ を取ります。絶対幅 $\rho d$ で再評価して両区間の共通部分を取れば、相対幅の上限が付きます。必要な精度は打ち消しの程度に依存します。$U=0$ の場合は初めから有理数の値が幅ゼロで得られます。

<details>
<summary>3区間の誤差保証、比較回数の限界、増分の相対幅を確かめるコード</summary>

```lean
namespace Kasumi.Impact.Port.GridBox
open Bracket Atlas.Cylinder

example {p : ℕ} {T : ℚ} (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100)
    (d : Design.Grid) (U x lag : ℚ) :
    let h := meshStep T d.n
    let D := (U : ℝ) * (1 - Real.exp (-2*(T:ℝ)))
    let X := point x
    let A := sub (implicitLoss p T d) (mul (gridCut p T d ht) (released p T))
    let Y := sub (mul (point U) A) (point (-lag))
    let Z := neg (mul (point U) (dropSize p T d))
    Holds X x ∧ Holds Y (speed h d.n * D + lag) ∧
      Holds Z (damping h d.n d.j * D) ∧ width X = 0 ∧
      width Y ≤ |U| * (gridScale T d * roundoff p) ∧
      width Z ≤ |U| * (trajectoryScale d * roundoff p) := by
  have c := gridCut_holds p ht hu d
  have b := sub_holds (implicitLoss_holds p ht d) (mul_holds c (released_holds p ht hu))
  have e := correction_holds p d.j (step_pos ht d)
  rw [cast_step] at e
  have z := mul_holds e (secant_holds p ht hu d)
  refine ⟨point_holds _, ?_, ?_, point_width _, ?_, ?_⟩
  · have s := speed_eq 1 (cast_pos ht d) d.steps
    rw [elapsed_release, Port.resolved, one_pow] at s
    have y := sub_holds (mul_holds (point_holds U) b) (point_holds (-lag))
    rw [←s, Rat.cast_neg, sub_neg_eq_add, mul_left_comm] at y
    exact y
  · have g := damping_eq 1 (cast_pos ht d) d.steps d.j
    rw [elapsed_release, real_drop (cast_pos ht d)] at g
    have v := neg_holds (mul_holds (point_holds U) z)
    rw [←mul_neg, ←g, mul_left_comm] at v
    exact v
  · rw [width_sub, point_width, add_zero, point_mul_width U _ (ordered b), width_sub]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    obtain ⟨hr,hb,hv⟩ := release_witness p ht hu
    have w := (unit_mul_width (gridCut_positive p ht hu d).le hr.le
      (gridCut_max p ht d) hb (ordered c) hv).trans
      (add_le_add (cut_control hp ht hu d) (release_control hp ht hu))
    refine (add_le_add (implicit_control p ht d) w).trans ?_
    unfold gridScale
    linarith only [mul_le_mul_of_nonneg_right (fraction_dom ht d) (roundoff_pos p).le]
  · rw [width_neg, dropSize, point_mul_width U _ (ordered z)]
    exact mul_le_mul_of_nonneg_left (drop_control p ht hu d) (abs_nonneg _)

example (r : Request) (o : Reading) (ht : Transcendental ℚ (reading r o)) (k : ℕ) :
    ∃ q : ℚ, (q : ℝ) < reading r o ∧ k < (resolve r o q).stage := by
  let l (i : ℕ) := (enclosure r o (precision i)).lo
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image (Finset.range (k+1)) l
    ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  have hq : (l j : ℝ) < reading r o :=
    lt_of_le_of_ne (reading_holds r o (precision j)).1 (ht.irrational.ne_rat (l j)).symm
  refine ⟨l j, hq, ?_⟩
  by_contra! h
  let i := (resolve r o (l j)).stage
  have hlo : (enclosure r o (precision i)).lo ≤ l j :=
    hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have hhi : l j < (enclosure r o (precision i)).hi :=
    Rat.cast_lt.mp (hq.trans_le (reading_holds r o (precision i)).2)
  have skip : ¬ (o = .damping ∧ l j = 0) := by
    rintro ⟨rfl, he⟩
    rw [he, Rat.cast_zero] at hq
    exact not_lt_of_ge hq.le (damping_bounds (cast_pos r.positive r.grid) r.grid.steps r.grid.j).2
  have hm : attempt r o (l j) i = none := by
    rw [attempt, if_neg skip, inspect, if_neg (not_lt_of_ge hhi.le),
      if_neg (not_lt_of_ge hlo), if_neg (fun he => hhi.ne' he.2)]
  exact Option.noConfusion (hm.symm.trans (resolved r o (l j)))


example (r : Request) (hu : r.U ≠ 0) {ρ : ℚ} (hr : 0 < ρ) :
    let a := enclosure r .probe (precision (resolve r .probe 0).stage)
    let d := max a.lo (-a.hi)
    let p := requiredBits (ρ*d) r.T r.U r.grid
    let s := restrict a.lo a.hi (enclosure r .probe p)
    Holds s (reading r .probe) ∧ 0 < d ∧ d ≤ max s.lo (-s.hi) ∧
      width s ≤ ρ * max s.lo (-s.hi) := by
  intro a d p s
  have ha := reading_holds r .probe (precision (resolve r .probe 0).stage)
  have hd : 0 < d := by
    by_contra! he
    have hl : a.lo ≤ 0 := (le_max_left _ _).trans he
    have hh : 0 ≤ a.hi := neg_nonpos.mp ((le_max_right _ _).trans he)
    have hm := resolved r .probe 0
    rw [attempt, if_neg (by simp)] at hm
    change inspect a 0 = some (resolve r .probe 0).order at hm
    rw [inspect, if_neg (not_lt_of_ge hh), if_neg (not_lt_of_ge hl)] at hm
    split at hm
    · rcases (ties r .probe 0).mp (Option.some.inj hm.symm) with h|h
      · cases h.1
      exact hu h.2.1
    cases hm
  have hs : d ≤ max s.lo (-s.hi) :=
    max_le_max (le_max_left _ _) (neg_le_neg (min_le_left _ _))
  refine ⟨restrict_holds (reading_holds r .probe p) ha.1 ha.2, hd, hs, ?_⟩
  exact (narrow a.lo a.hi (enclosure r .probe p)).trans
    ((reading_width r .probe (p:=p) (mul_pos hr hd) le_rfl).trans
      (mul_le_mul_of_nonneg_left hs hr.le))

end Kasumi.Impact.Port.GridBox
```

</details>

追試するときは、上の検証手順で `python3 -B verify.py gridbox` に `--keep` を付けて、コンパイル結果を残してください。以下の `run` には `Audit logs` として表示されたディレクトリを指定します。2つの Lean ブロックにある計5つの例を上から順に読み込みます。

```sh
(
run=build/gridbox-XXXXXXXX
out=$(cd "$run/olean" && pwd) || exit 1
lib="$PWD/build/mathlib-c44e0c8ee63ca166450922a373c7409c5d26b00b"
awk '/^```lean$/ {copy=1; next} /^```$/ {copy=0} copy' records/gridbox/README.md |
  (cd "${MATHLIB_PROJECT:-$PWD/proofs}" && lake env sh -c '
    export LEAN_PATH="$1:$2:$LEAN_PATH"
    exec lean --trust=0 -DwarningAsError=true --stdin
  ' check "$out" "$lib")
)
```

PDF は Python の `typst==0.15.2` を用意して `python3 typeset.py gridbox` で再生成できます。
