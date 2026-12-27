import MedianHeatScalar

/-! Normalizing each pressure by its band leaves one unknown sum of reciprocals in the shock term. The gross energy is already fixed by the first power sum. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
open Kasumi.BuriedFV
variable {A : Range} {J : List ℝ} {S T : Train A}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def ratio {K : Type} [_root_.Field K] (l h : K) := (l+3)/(h-l)
def amplitude {K : Type} [_root_.Field K] (l h t : K) := 64*t/(h-l)
def risk (l h t d : ℝ) := amplitude l h t*error (ratio l h) d
def incoming (A : Range) (t a : ℝ) := 4*t*(3*(A.lo+3)+(A.hi-A.lo)*a)
def shockAt (A : Range) (t a z : ℝ) := incoming A t a-96*t+amplitude A.lo A.hi t*z

theorem ratio_pos (ha : A.lo<A.hi) : 0<ratio A.lo A.hi :=
  div_pos (by linarith only [A.strong]) (sub_pos.mpr ha)

theorem amp_nonneg (ha : A.lo<A.hi) (ht : 0≤t) : 0≤amplitude A.lo A.hi t :=
  div_nonneg (by positivity) (sub_nonneg.mpr ha.le)

theorem units_sum (ha : A.lo<A.hi) (S : Train A) :
    (A.hi-A.lo)*powers (Lobe.units S) 1=S.points.sum-S.points.length*A.lo := by
  have he : (fun x => (A.hi-A.lo)*percent A x)=(fun x => x+ -A.lo) := by
    funext x
    rw [percent,mul_div_cancel₀ _ (sub_pos.mpr ha).ne',sub_eq_add_neg]
  have hh := test_scale S.points (percent A) (A.hi-A.lo)
  rw [he,test_add,test_constant] at hh
  simpa [powers,Lobe.units,testSum,sub_eq_add_neg] using hh.symm

theorem units_inv (S : Train A) :
    total (ratio A.lo A.hi) (Lobe.units S)=(A.hi-A.lo)*testSum S.points invPressure := by
  have hh : (fun x => pole (ratio A.lo A.hi+percent A x))=
      fun x => (A.hi-A.lo)*invPressure x := by
    funext x
    rw [pole,ratio,percent,←add_div,show A.lo+3+(x-A.lo)=x+3 by ring,
      div_div_eq_mul_div,one_mul,invPressure,mul_div_assoc',mul_one]
  rw [←test_scale]
  simp only [total,Lobe.units,testSum,List.map_map,Function.comp_def,hh]

theorem gross_sum (ha : A.lo<A.hi) (hl : S.points.length=3) (t : ℝ) :
    gross S t=incoming A t (powers (Lobe.units S) 1) := by
  rw [gross,test_add,test_constant,incoming,units_sum ha,hl]
  simp [testSum]
  left
  ring

theorem shock_formula (ha : A.lo<A.hi) (hl : S.points.length=3)
    (ht : t∈Icc 0 (window A)) :
    readShock D g y₀ α L hL S t=shockAt A t (powers (Lobe.units S) 1)
      (total (ratio A.lo A.hi) (Lobe.units S)) := by
  rw [shock_sum _ _ _ _ _ _ _ _ ht,rates_rewritten,test_add,test_constant,hl,
    shockAt,incoming,units_sum ha,hl,units_inv,amplitude,←mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
  simp [testSum,show HMul.hMul (1:ℝ)=(fun x : ℝ => x) by funext x;exact one_mul x]
  ring

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.ratio_pos
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.amp_nonneg
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.units_sum
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.units_inv
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.gross_sum
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.shock_formula
