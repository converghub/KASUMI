import ImpactDiffuseFrontShearTrapezoid

/-!
A finite rule for the lateral integral of a continuous function of bounded variation. The
estimator may itself be discontinuous. Only its values at the spatial nodes enter the
inequality.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Finset

variable (f v g : ℝ → ℝ) (ε : ℝ)
variable (hf : Continuous f) (hv : ∀ a b, a ≤ b → |f b-f a| ≤ v b-v a)
variable (hg : ∀ z, |g z-f z| ≤ ε)

include hv hg in
theorem endpoint_control (a b x : ℝ) (hx : x ∈ Icc a b) :
    |(g a+g b)/2 - f x| ≤ ε+(v b-v a)/2 := by
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hv _ _ hx.1)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hv _ _ hx.2)
  obtain ⟨ha,hc⟩ := abs_le.mp (hg a)
  obtain ⟨hb,hd⟩ := abs_le.mp (hg b)
  constructor <;> linarith only [h₁,h₂,h₃,h₄,ha,hc,hb,hd]

include hf hv hg in
theorem interval_control (a b : ℝ) (hab : a ≤ b) :
    |(b-a)*((g a+g b)/2) - ∫ x in a..b, f x| ≤ (b-a)*(ε+(v b-v a)/2) := by
  let u := (g a+g b)/2
  let r := ε+(v b-v a)/2
  have hl : ∀ x ∈ Icc a b, u-r ≤ f x := fun x hx =>
    sub_le_comm.mp (abs_le.mp (endpoint_control f v g ε hv hg _ _ x hx)).2
  have hr : ∀ x ∈ Icc a b, f x ≤ u+r := by
    intro x hx
    have h : -r ≤ u-f x := (abs_le.mp (endpoint_control f v g ε hv hg _ _ x hx)).1
    linarith only [h]
  have h₁ := intervalIntegral.integral_mono_on (μ:=volume) hab
    intervalIntegrable_const (hf.intervalIntegrable _ _) hl
  have h₂ := intervalIntegral.integral_mono_on (μ:=volume) hab
    (hf.intervalIntegrable _ _) intervalIntegrable_const hr
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁ h₂
  change |(b-a)*u - ∫ x in a..b, f x| ≤ (b-a)*r
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

include hf hv hg in
theorem spatial_control (A : ℕ → ℝ) (n : ℕ) (δ : ℝ)
    (hd : 0 ≤ δ) (ha : ∀ i, A (i+1)-A i = δ) :
    |trapezoids n A (g ∘ A) - ∫ x in (A 0)..(A (n+1)), f x| ≤
      (A (n+1)-A 0)*ε + δ/2*(v (A (n+1))-v (A 0)) := by
  have h (i : ℕ) (_ : i ∈ range (n+1)) :
      |(A (i+1)-A i)*(((g ∘ A) i+(g ∘ A) (i+1))/2) - ∫ x in A i..A (i+1), f x| ≤
        (A (i+1)-A i)*ε + δ/2*((v ∘ A) (i+1)-(v ∘ A) i) := by
    have hi : A i ≤ A (i+1) := sub_nonneg.mp ((ha i).symm ▸ hd)
    apply (interval_control f v g ε hf hv hg _ _ hi).trans
    simp only [Function.comp_apply,ha]
    exact le_of_eq (by ring)
  have hs := sum_le_sum h
  rw [sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,sum_range_sub,sum_range_sub] at hs
  rw [trapezoids,←intervalIntegral.sum_integral_adjacent_intervals
    (fun j (_ : j < n+1) => hf.intervalIntegrable (A j) (A (j+1))),←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans hs

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.endpoint_control
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.interval_control
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.spatial_control
