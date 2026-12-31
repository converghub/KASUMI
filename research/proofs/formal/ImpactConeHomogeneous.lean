import ImpactConeFaces

/-! A row-level proof of the strict-feasibility reduction used by the archive checker. An extra scale is enough for any finite number of open coordinates. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]

variable [Fintype J] {A : J → I → K} {b : I → K} {d : J → K}


omit [Fintype I] in
theorem lift_primal (h : Fits A b d) :
    Primal univ (homogenize A b) (shift A b d) := by
  obtain ⟨x,hx,hh⟩ := h
  obtain ⟨t,ht,hu⟩ := rescale hx
  let w : Option J → K := fun o => Option.elim o t (fun j => (1+t)*x j-d j)
  have he : ∀ j, w (some j) = (1+t)*x j-d j := fun _ => rfl
  refine ⟨w,fun i => ?_,fun i => ?_⟩
  · cases i with
    | none => exact ht
    | some j => exact sub_nonneg.mpr (hu j)
  rw [at_option,shift]
  have hw : act univ A (fun j => w (some j)) i = (1+t)*act univ A x i-act univ A d i := by
    simp only [act,he,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  rw [hw,show w none = t from rfl]
  linarith only [mul_le_mul_of_nonneg_left (hh i) (show 0 ≤ 1+t by positivity)]

omit [Fintype I] in
theorem lower_primal (hd : ∀ j, 0 ≤ d j)
    (h : Primal univ (homogenize A b) (shift A b d)) :
    Fits A b d := by
  obtain ⟨w,hw,hh⟩ := h
  refine ⟨_,from_scaled (hw none) hd (fun j => hw (some j)),fun i => ?_⟩
  have h := hh i
  rw [at_option,shift] at h
  have ht : 0 < 1+w none := add_pos_of_pos_of_nonneg one_pos (hw none)
  have he :
      act univ A (fun j => (w (some j)+d j)/(1+w none)) i =
      (act univ A (fun j => w (some j)) i+act univ A d i)/(1+w none) := by
    simp only [act,div_mul_eq_mul_div,add_mul]
    simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib]
  rw [he,div_le_iff₀ ht]
  linarith only [h]

omit [Fintype I] in
theorem exact_lift (hd : ∀ j, 0 ≤ d j) :
    Fits A b d ↔ Primal univ (homogenize A b) (shift A b d) :=
  ⟨lift_primal,lower_primal hd⟩

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.lift_primal
#print axioms Kasumi.Impact.Cone.lower_primal
#print axioms Kasumi.Impact.Cone.exact_lift
