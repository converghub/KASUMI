import BuriedWeakBox

/-! Stitch adjacent open-left, closed-right intervals, retaining the proof of integrability at each step. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open MeasureTheory

structure IntegralAt (f : ℝ → ℝ) (l u A : ℝ) : Prop where
  finite : IntervalIntegrable f volume l u
  result : (∫ x in l..u, f x) = A

variable {f g h : ℝ → ℝ} {a b c A C : ℝ}

theorem integral_congr_on (hab : a ≤ b) (hf : IntegralAt f a b A) (he : EqOn f g (Ioc a b)) :
    IntegralAt g a b A := by
  have hae : f =ᵐ[volume.restrict (uIoc a b)] g := by
    rw [uIoc_of_le hab]
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => he hx)
  exact ⟨hf.finite.congr hae,(intervalIntegral.integral_congr_ae_restrict hae).symm.trans hf.result⟩

theorem adjacent (hf : IntegralAt f a b A) (hg : IntegralAt f b c C) :
    IntegralAt f a c (A+C) :=
  ⟨hf.finite.trans hg.finite,by
    rw [←intervalIntegral.integral_add_adjacent_intervals hf.finite hg.finite,hf.result,hg.result]⟩

theorem graft (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegralAt f a b A) (hg : IntegralAt g b c C)
    (hl : EqOn f h (Ioc a b)) (hr : EqOn g h (Ioc b c)) : IntegralAt h a c (A+C) :=
  adjacent (integral_congr_on hab hf hl) (integral_congr_on hbc hg hr)

theorem bridge {α : Type*} (F : ℝ → α → ℝ) {left right : ℝ → α}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegralAt (fun x => F x (left x)) a b A)
    (hg : IntegralAt (fun x => F x (right x)) b c C) :
    IntegralAt (fun x => F x (if x ≤ b then left x else right x)) a c (A+C) := by
  apply graft hab hbc hf hg
  · intro x hx
    exact congrArg (F x) (if_pos hx.2).symm
  intro x hx
  exact congrArg (F x) (if_neg (not_le.mpr hx.1)).symm

theorem reflected (hf : IntegralAt f 0 2 A) (d : ℝ) :
    IntegralAt (fun X => f (d-X)) (d-2) d A := by
  refine ⟨?_,?_⟩
  · simpa only [sub_zero] using (hf.finite.comp_sub_left d).symm
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_sub_cancel,hf.result]

theorem shifted (hf : IntegralAt f 0 2 A) (d : ℝ) :
    IntegralAt (fun X => f (X-d)) d (d+2) A := by
  have h : (fun X => f (X-d)) = fun X => f (-d+X) := by
    funext X
    rw [sub_eq_neg_add]
  rw [h]
  refine ⟨?_,?_⟩
  · simpa only [sub_neg_eq_add,zero_add,add_comm (2:ℝ)] using hf.finite.comp_add_left (-d)
  rw [intervalIntegral.integral_comp_add_left,neg_add_cancel,neg_add_cancel_left,hf.result]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.integral_congr_on
#print axioms Kasumi.BuriedWeak.adjacent
#print axioms Kasumi.BuriedWeak.graft
#print axioms Kasumi.BuriedWeak.bridge
#print axioms Kasumi.BuriedWeak.reflected
#print axioms Kasumi.BuriedWeak.shifted
