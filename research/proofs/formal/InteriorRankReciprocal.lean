import InteriorRankLog

/-! The exact physical shock half-difference for two rows related by a vertical shift is a rational expression in the first row and the shift. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

open Buried.Moment.Higher Buried.Moment.Higher.Optic BuriedFV
variable {A : Buried.Range} {J : List ℝ} {T : Train A}
variable (D : ℝ) (b₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def ratio {K : Type} [_root_.Field K] (l u : K) := (l+3)/(u-l)
def lowerPrice {K : Type} [_root_.Field K] [LinearOrder K] (l u t a : K) (f : Fin n → K) :=
  32*t/(u-l)*|translateGap (ratio l u) a f|

theorem ratio_positive (ha : A.lo<A.hi) : 0<ratio A.lo A.hi :=
  div_pos (by linarith only [A.strong]) (sub_pos.mpr ha)

theorem rate_identity (ha : A.lo<A.hi) (hx : x∈Icc (0:ℝ) 1) :
    rate (Median.inflate A x) = (A.lo-5)+(A.hi-A.lo)*x+
      (16/(A.hi-A.lo))*(1/(ratio A.lo A.hi+x)) := by
  have hp := Median.inflate_admits A hx
  have hq : 0<A.lo+(A.hi-A.lo)*x+3 := by
    have ht : 0<A.lo+(A.hi-A.lo)*x := positive hp
    linarith only [ht]
  have hb := sub_pos.mpr ha
  have hr := add_pos_of_pos_of_nonneg (ratio_positive ha) hx.1
  have he : (A.hi-A.lo)*(ratio A.lo A.hi+x)=A.lo+(A.hi-A.lo)*x+3 := by
    rw [mul_add,ratio,mul_div_cancel₀ _ hb.ne']
    ring
  rw [rate_form hp,Median.inflate,←he]
  field_simp
  ring

theorem heat_expression (ha : A.lo<A.hi) (hf : Boxed f) (t : ℝ) :
    heat A t f=4*t*(n*(A.lo-5)+(A.hi-A.lo)*(∑ i, f i)+
      (16/(A.hi-A.lo))*reciprocal (ratio A.lo A.hi) f) := by
  rw [heat,reciprocal]
  simp only [rate_identity ha (hf _),Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem equal_linear (hn : 2≤n) (hm : moments f=moments g) : ∑ i, f i=∑ i, g i := by
  simpa only [moments,pow_one] using congrFun hm (⟨1,by omega⟩ : Fin n)

theorem heat_gap (ha : A.lo<A.hi) (hn : 2≤n) (hf : Boxed f) (hg : Boxed g)
    (hm : moments f=moments g) (t : ℝ) :
    heat A t f-heat A t g=
    64*t/(A.hi-A.lo)*(reciprocal (ratio A.lo A.hi) f-reciprocal (ratio A.lo A.hi) g) := by
  rw [heat_expression ha hf,heat_expression ha hg,equal_linear hn hm]
  ring

theorem exact_price (ha : A.lo<A.hi) (hn : 2≤n) (ht : 0≤t) (hf : Boxed f) (hg : Boxed g)
    (he : monicRow f-monicRow g=C a) :
    halfGap (heat A t) (f,g)=lowerPrice A.lo A.hi t a f := by
  have hb := sub_pos.mpr ha
  change |heat A t f-heat A t g|/2=_
  rw [heat_gap ha hn hf hg (level_moments he),
    translate_exact (ratio_positive ha) hf hg he,abs_mul,abs_of_nonneg
      (show 0≤64*t/(A.hi-A.lo) by positivity),lowerPrice]
  ring

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.ratio_positive
#print axioms Kasumi.InteriorRank.rate_identity
#print axioms Kasumi.InteriorRank.heat_expression
#print axioms Kasumi.InteriorRank.equal_linear
#print axioms Kasumi.InteriorRank.heat_gap
#print axioms Kasumi.InteriorRank.exact_price
