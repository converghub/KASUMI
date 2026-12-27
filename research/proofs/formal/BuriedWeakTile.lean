import BuriedWeakAssemble
import BuriedRecord

noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable (P : Setup) (z : ℝ) (i : I) (m : Kind) (φ : Test)
  (h : Admits a p) (c r : ℝ) (t₀ t₁ : ℝ)

variable {t₀ t₁} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

def tile (t₀ t₁ : ℝ) :=
  radialSum P z i m φ h c 1 t₀ t₁ + radialSum P z i m φ h c (-1) t₀ t₁

def pairMass (a : Range) (p c t₀ t₁ : ℝ) :=
  pulse P.D c 1 P.L i m φ t₀ t₁ a p + pulse P.D c (-1) P.L i m φ t₀ t₁ a p

theorem pair_vanishes (hc : conservative m) (a : Range) (p c t₀ t₁ : ℝ) :
    pairMass P i m φ a p c t₀ t₁ = 0 := by
  simp [pairMass,pulse,no_atom hc]

include ht hj

theorem tile_balance :
    tile P z i m φ h c t₀ t₁ + pairMass P i m φ a p c t₀ t₁ =
      external P z i m φ t₀ t₁ (c+2) - external P z i m φ t₀ t₁ (c-2) := by
  have h₁ := radial_balance P z i m φ h c 1 (by norm_num) ht hj
  have h₂ := radial_balance P z i m φ h c (-1) (by norm_num) ht hj
  simp only [one_mul,neg_one_mul,←sub_eq_add_neg] at h₁ h₂
  unfold tile pairMass
  linear_combination h₁+h₂

theorem tile_conservative (hc : conservative m) :
    tile P z i m φ h c t₀ t₁ =
      external P z i m φ t₀ t₁ (c+2) - external P z i m φ t₀ t₁ (c-2) := by
  simpa only [pair_vanishes P i m φ hc,add_zero] using tile_balance P z i m φ h c ht hj

omit hj in
theorem end_flux {ξ : ℝ} (hφ : ∀ t ∈ Icc t₀ t₁, φ.val t (ξ+P.D*t)=0) :
    external P z i m φ t₀ t₁ ξ=0 := by
  rw [external,←intervalIntegral.integral_zero (a:=t₀) (b:=t₁)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t ht'
  simp [hφ t ht']

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.pair_vanishes
#print axioms Kasumi.BuriedWeak.tile_balance
#print axioms Kasumi.BuriedWeak.tile_conservative
#print axioms Kasumi.BuriedWeak.end_flux
