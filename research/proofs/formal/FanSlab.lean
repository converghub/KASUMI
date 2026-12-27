import FanIntegrand

/-! Integral balance with nonzero test values at all time and spatial boundaries. Only the values on this closed strip enter the result. -/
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

variable (D c r : ℝ) (φ : Test4) (R : Rect) (Q : Current)
variable {t₀ t₁ : ℝ} (l u : Wall)

variable (C : FluxEval)

def inventory (l u : Wall) (t : ℝ) :=
  ∫ x in l.pos t..u.pos t, rectI R (fun v =>
    C.U ((t,r*x),v) * φ.val ((t,lab D c r t x),v))

def rateNormal (l : Wall) (t : ℝ) (v : Cross) :=
  r*C.F ((t,r*l.pos t),v) - l.speed*C.U ((t,r*l.pos t),v)

def boundaryX (t₀ t₁ : ℝ) (l : Wall) :=
  ∫ t in t₀..t₁, rectI R (fun v =>
    rateNormal r C l t v * φ.val ((t,lab D c r t (l.pos t)),v))

def weakTerm (t₀ t₁ : ℝ) (l u : Wall) :=
  twoD l u t₀ t₁ (testedVolume D c r φ R C) + inventory D c r φ R C l u t₀ -
    inventory D c r φ R C l u t₁

variable (ht : t₀ ≤ t₁) (hx : ∀ t ∈ Icc t₀ t₁, l.pos t ≤ u.pos t)
  (hm : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc (l.pos t) (u.pos t), ∀ v, Models Q C ((t,r*x),v))

include ht hm
theorem boundary_equiv (w : Wall)
    (hw : ∀ t ∈ Icc t₀ t₁, w.pos t ∈ Icc (l.pos t) (u.pos t)) :
    boundaryX D c r φ R C t₀ t₁ w = crossing D c r φ R Q t₀ t₁ w := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  apply across_eq
  intro v
  have e := hm t h _ (hw t h) v
  rw [rateNormal,e.front,e.time]
  rfl

include hx
omit ht in
theorem inventory_equiv {t : ℝ} (h : t ∈ Icc t₀ t₁) :
    inventory D c r φ R C l u t = stockAt D c r φ R Q l u t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (hx t h)]
  intro x e
  apply across_eq
  intro v
  rw [(hm t h x e v).time]
  rfl

theorem weak_region (hr : r^2=1) :
    weakTerm D c r φ R C t₀ t₁ l u =
      boundaryX D c r φ R C t₀ t₁ u - boundaryX D c r φ R C t₀ t₁ l := by
  rw [boundary_equiv D c r φ R Q l u C ht hm u (fun t h => right_mem_Icc.mpr (hx t h)),
      boundary_equiv D c r φ R Q l u C ht hm l (fun t h => left_mem_Icc.mpr (hx t h)),
      ←normalTransport D c r φ R Q l u hr ht hx,region,weakTerm,
      inventory_equiv D c r φ R Q l u C hx hm (left_mem_Icc.mpr ht),
      inventory_equiv D c r φ R Q l u C hx hm (right_mem_Icc.mpr ht)]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (hx t h)]
  intro x e
  exact tested_equiv D c r φ R Q C t x (hm t h x e)

end Kasumi.Fan
#print axioms Kasumi.Fan.boundary_equiv
#print axioms Kasumi.Fan.inventory_equiv
#print axioms Kasumi.Fan.weak_region
