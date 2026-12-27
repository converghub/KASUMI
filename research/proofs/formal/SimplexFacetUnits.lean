import SimplexFacet
import SimplexShapeUnits

/-! Common factorial denominator for exact curved face fluxes. P2
velocity times a product of d-1 tangent factors has degree at most
d+1. A term containing the omitted label vanishes on that face. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ}

def normalizedFace (R : Rule I n) (f : Side I) : Scalar I →ₗ[ℝ] ℝ :=
  (fact (2*Fintype.card I) / fact (Fintype.card I - 1)) • R.Q f

def facetUnits (f : Side I) (r : BPower I) : ℕ :=
  if r f = 0 then
    Nat.factorial (2*Fintype.card I) / Nat.factorial (Fintype.card I - 1 + total r) *
      ∏ g, Nat.factorial (r g)
  else 0

def velocityWeight (f : Side I) (r : BPower I) (p : Slot I) : ℤ :=
  ∑ i, signs p i * facetUnits f (r + exponents p i)

omit [DecidableEq I] in
theorem normalized_rate (R : Rule I n) (f : Side I) (v : Field I) :
    normalizedFace R f (normal v f) = fact (2*Fintype.card I) * rate R v f := by
  simp only [normalizedFace,LinearMap.smul_apply,smul_eq_mul,rate,div_eq_mul_inv]
  ring

omit [DecidableEq I] in
theorem normalized_scale (R : Rule I n) (f : Side I) (a : ℝ) (p : Scalar I) :
    normalizedFace R f (fun x => a*p x) = a*normalizedFace R f p :=
  (normalizedFace R f).map_smul a p

omit [DecidableEq I] in
theorem normalized_sum {α : Type} [Fintype α] (R : Rule I n) (f : Side I) (p : α → Scalar I) :
    normalizedFace R f (fun x => ∑ i, p i x) = ∑ i, normalizedFace R f (p i) := by
  rw [show (fun x => ∑ i, p i x) = ∑ i, p i by funext x; simp only [sum_apply],map_sum]

variable [Nonempty I]

omit [DecidableEq I] in
theorem facet_product (f : Side I) (r : BPower I) (hr : total r ≤ Fintype.card I + 1)
    (hf : r f = 0) :
    (facetUnits f r : ℝ) * fact (Fintype.card I - 1 + total r) =
      fact (2*Fintype.card I) * numerator r := by
  have hs : 0 < Fintype.card I := Fintype.card_pos
  have h : Nat.factorial (2*Fintype.card I) / Nat.factorial (Fintype.card I - 1 + total r) *
      Nat.factorial (Fintype.card I - 1 + total r) = Nat.factorial (2*Fintype.card I) :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have he := congrArg (fun n : ℕ => (n : ℝ)) h
  rw [facetUnits,if_pos hf]
  unfold numerator fact
  simp only [Nat.cast_mul,Nat.cast_prod] at he ⊢
  rw [← he]
  ring

theorem facet_normalized (R : Rule I n) (hn : Fintype.card I + 2 ≤ n)
    (f : Side I) (r : BPower I) (hr : total r ≤ Fintype.card I + 1) :
    normalizedFace R f (baryMon r) = (facetUnits f r : ℝ) := by
  rw [normalizedFace,LinearMap.smul_apply,smul_eq_mul,facet_moment_high R _ _ (by omega)]
  by_cases h : r f = 0
  · rw [if_pos h,moment]
    have he := facet_product f r hr h
    field_simp [fact_nonzero]
    linear_combination -fact (Fintype.card I-1) * he
  · simp [h,facetUnits]

theorem slot_normalized (R : Rule I n) (hn : Fintype.card I + 2 ≤ n)
    (f : Side I) (r : BPower I) (hr : total r ≤ Fintype.card I - 1) (p : Slot I) :
    normalizedFace R f (fun x => baryMon r x * shapeFn p x) =
      (velocityWeight f r p : ℝ) := by
  have he (x : Pt I) : baryMon r x * shapeFn p x =
      ∑ i, (signs p i : ℝ)*baryMon (r + exponents p i) x := by
    rw [shape_decompose,combine,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← bary_product,slotMon,mul_left_comm]
  simp only [he,normalized_sum R f (fun i x => (signs p i : ℝ)*baryMon (r + exponents p i) x),
    normalized_scale,velocityWeight,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  refine sum_congr rfl fun i _ => congrArg ((signs p i : ℝ) * ·) (facet_normalized R hn f _ ?_)
  have hs : 0 < Fintype.card I := Fintype.card_pos
  have hd := slot_degree p i
  rw [total_sum]
  omega

end Kasumi.Simplex

#print axioms Kasumi.Simplex.normalized_rate
#print axioms Kasumi.Simplex.normalized_scale
#print axioms Kasumi.Simplex.normalized_sum
#print axioms Kasumi.Simplex.facet_product
#print axioms Kasumi.Simplex.facet_normalized
#print axioms Kasumi.Simplex.slot_normalized
