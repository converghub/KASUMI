import FanTested

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedWeak (Test4 Event Cross Rect Wall τ ex ey ez partialAt test_cont derivative_cont
  twoD lab weak_strip across_sub across_add across_interval across_moving across_eq
  ray yAxis zAxis stream Kind times fixed shock contact movingEdge)
open EulerRay (Axis)
open StiffPhase (EOS)
local notation "rectI" => BuriedWeak.across

variable {a : Range} {p t : ℝ} (h : Admits a p)
variable (D B α c r : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)
variable (φ : Test4) (R : Rect)
variable {t₀ t₁ : ℝ} (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

open Buried (Train)
open BuriedWeak (Index site finish ok conservative)
variable (T : Train a) (ξ : ℝ)

open BuriedWeak (IntegralAt integral_congr_on bridge shifted reflected boundary)

include ht
theorem model_domain (Q : Current) (C : FluxEval) (l u : Wall)
    (hx : ∀ t ∈ Icc t₀ t₁, l.pos t ≤ u.pos t)
    (hm : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc (l.pos t) (u.pos t), ∀ v, Models Q C ((t,r*x),v)) :
    Domain l.pos u.pos (readSlab D c r φ R C) t₀ t₁ (weakTerm D c r φ R C t₀ t₁ l u) := by
  have he (b : Bool) (t : ℝ) (e : t ∈ Icc t₀ t₁) :
      IntegralAt (readSlab D c r φ R C b t) (l.pos t) (u.pos t)
        (sliceD l.pos u.pos (extendedSlab D c r φ R Q) b t) := by
    apply integral_congr_on (hx t e) (f:=extendedSlab D c r φ R Q b t)
      ⟨(extended_cont D c r φ R Q b t).intervalIntegrable _ _,rfl⟩
    exact fun x h' => (spatial_equiv D c r φ R Q C b t x (hm t e x (Ioc_subset_Icc_self h'))).symm
  refine ⟨fun b t e => (he b t e).finite,?_,rfl⟩
  apply ((extended_time_cont D c r φ R Q l u).intervalIntegrable _ _).congr
  rw [uIoc_of_le ht]
  exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
    (he true x (Ioc_subset_Icc_self hx)).result.symm

include hj
theorem covered_domain {w : Field} (A : Atlas w) (l u : Wall)
    (hx : ∀ t ∈ times a, l.pos t ≤ u.pos t)
    (hc : ∀ t ∈ times a, ∀ x ∈ Icc (l.pos t) (u.pos t), ∀ v, Covers D B i A ((t,r*x),v))
    (he : ∀ t ∈ times a, Recovered w t)
    (hf : ∀ t ∈ times a, ∀ x ∈ Icc (l.pos t) (u.pos t), Local w t (r*x)) :
    Domain l.pos u.pos (readSlab D c r φ R (flowOn D B L hL i m w)) t₀ t₁
      (weakTerm D c r φ R (flowOn D B L hL i m w) t₀ t₁ l u) := by
  apply model_domain _ _ _ _ _ ht (liftCurrent D L hL i m A) _ _ _ (fun t h' => hx t (hj h'))
  intro t h' x ex v
  exact actual_model D B v.2 L hL i m v.1 A (hc t (hj h') x ex v) (hf t (hj h') x ex)
    (he t (hj h'))

end Kasumi.Fan
#print axioms Kasumi.Fan.model_domain
#print axioms Kasumi.Fan.covered_domain
