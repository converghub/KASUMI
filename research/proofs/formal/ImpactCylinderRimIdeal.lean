import ImpactCylinderRimSignal

/-! The limiting design separates drag by one difference of readings.
The drag row dominates both shear rows and the slip row in the dual
sup norm, leaving only the shock row in competition. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def idealSignal (p : ℝ) (x : Channels) : Channels :=
  let t := rawTotal x
  ![t,t+p*(x 1+x 2+x 3+x 4),
    t+p*((1+contrast)/2*x 1+(x 2+x 3)/2),t+p*((1-contrast)/2*x 1+(x 2+x 3)/2),
    t+p*(x 1/2+x 2)]

def idealRows (p : ℝ) : Fin 5 → Channels :=
  let k := 1/(2*contrast)
  ![![p+1,-1,0,0,0],![0,0,2*k,-2*k,0],![-1,0,-k,k,1],
    ![-1,0,1-k,1+k,-1],![1,1,-1,-1,0]]

def idealDecode (p : ℝ) (y : Channels) : Channels :=
  fun i => (∑ j, idealRows p i j * y j) / p

def rowCost (p : ℝ) : Channels :=
  ![1+2/p,dragFloor p,(2+1/contrast)/p,(2+1/contrast)/p,4/p]

variable {p : ℝ}

theorem ideal_inverse (hp : 0 < p) (x : Channels) : idealDecode p (idealSignal p x) = x := by
  have hc := contrast_range.1
  funext j
  fin_cases j <;> simp [idealDecode,idealRows,idealSignal,Fin.sum_univ_five,rawTotal] <;>
    field_simp <;> ring

theorem ideal_norm (hp : 0 < p) (i : Fin 5) :
    (∑ j, |idealRows p i j|) / p = rowCost p i := by
  obtain ⟨hc,hc'⟩ := contrast_range
  have hk : 1 < 1/(2*contrast) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hl : 0 < 1+1/(2*contrast) := by linarith
  by_cases hi : i = 3
  · subst i
    rw [Fin.sum_univ_five]
    change (|-1|+|0|+|1-1/(2*contrast)|+|1+1/(2*contrast)|+|-1|)/p = (2+1/contrast)/p
    rw [abs_of_neg (sub_neg.mpr hk),abs_of_pos hl]
    norm_num
    ring
  fin_cases i <;> first | exact absurd rfl hi | (
    simp [idealRows,Fin.sum_univ_five,rowCost,dragFloor,abs_of_pos (add_pos hp one_pos),
      abs_inv,abs_mul,abs_of_pos hc]; field_simp; ring)

theorem row_dominated (hp : 0 < p) (i : Fin 5) (hi : i ≠ 0) :
    rowCost p i ≤ dragFloor p := by
  obtain ⟨hc,hc'⟩ := contrast_range
  have h : (2+1/contrast)/p ≤ dragFloor p := by
    rw [dragFloor,mul_comm p,← div_div,div_le_div_iff_of_pos_right hp,
      ← le_sub_iff_add_le,← sub_div,le_div_iff₀ hc]
    linarith
  have h' : 4/p ≤ dragFloor p := by
    rw [dragFloor,mul_comm p,← div_div,div_le_div_iff_of_pos_right hp,le_div_iff₀ hc]
    linarith
  fin_cases i
  · exact False.elim (hi rfl)
  · exact le_rfl
  · exact h
  · exact h
  exact h'

theorem ideal_stability (hp : 0 < p) (i : Fin 5) (x : Channels) {r : ℝ}
    (hx : ∀ j, |idealSignal p x j| ≤ r) : |x i| ≤ rowCost p i * r := by
  have he := congrFun (ideal_inverse hp x) i
  rw [← he,idealDecode,abs_div,abs_of_pos hp,← ideal_norm hp i,div_mul_eq_mul_div,Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.ideal_inverse
#print axioms Kasumi.Impact.Atlas.Cylinder.ideal_norm
#print axioms Kasumi.Impact.Atlas.Cylinder.row_dominated
#print axioms Kasumi.Impact.Atlas.Cylinder.ideal_stability
