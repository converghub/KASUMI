import InteractionRadial
import InteractionFold

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

section Tile
variable (P : FlowData) (z : ℝ) (i : I) (m : Kind) (φ : Test)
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

omit ht hj
end Tile

section Series
variable (P : FlowData) (z : ℝ) (i : I) (m : Kind) (φ : Test)
  (T : Buried.Train a) (ξ : ℝ) (t₀ t₁ : ℝ)

def trainVolume :=
  ∑ k : Index T, tile P z i m φ (ok T k) (site ξ k.val) t₀ t₁
def trainPulse :=
  ∑ k : Index T, pairMass P i m φ a (T.points.get k) (site ξ k.val) t₀ t₁

theorem zero_pulse (hc : conservative m) : trainPulse P i m φ T ξ t₀ t₁ = 0 := by
  simp [trainPulse,pair_vanishes P i m φ hc]

variable {t₀ t₁} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include ht hj

theorem weak_train :
    trainVolume P z i m φ T ξ t₀ t₁ + trainPulse P i m φ T ξ t₀ t₁ =
      external P z i m φ t₀ t₁ (finish T ξ)-external P z i m φ t₀ t₁ ξ := by
  rw [trainVolume,trainPulse,←Finset.sum_add_distrib,←telescope T ξ]
  exact Finset.sum_congr rfl fun k _ => tile_balance P z i m φ (ok T k) _ ht hj

theorem conservative_train (hc : conservative m) :
    trainVolume P z i m φ T ξ t₀ t₁ =
      external P z i m φ t₀ t₁ (finish T ξ)-external P z i m φ t₀ t₁ ξ := by
  simpa only [zero_pulse P i m φ T ξ t₀ t₁ hc,add_zero] using weak_train P z i m φ T ξ ht hj

theorem interior_train (hc : conservative m)
    (hl : ∀ t ∈ Icc t₀ t₁, φ.val t (ξ+P.D*t)=0)
    (hr : ∀ t ∈ Icc t₀ t₁, φ.val t (finish T ξ+P.D*t)=0) :
    trainVolume P z i m φ T ξ t₀ t₁=0 := by
  rw [conservative_train P z i m φ T ξ ht hj hc,
    end_flux P z i m φ ht hr,end_flux P z i m φ ht hl,sub_self]
end Series

variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)
theorem slice_train (i : I) (m : Kind) (φ : Test4) (t₀ t₁ : ℝ) (u : Cross) :
    foldTrain P T ξ (slice P i m φ t₀ t₁ u) =
      trainVolume P u.2 i m (restrict φ u) T ξ t₀ t₁ := rfl

end Kasumi.Interaction
#print axioms Kasumi.Interaction.pair_vanishes
#print axioms Kasumi.Interaction.tile_balance
#print axioms Kasumi.Interaction.tile_conservative
#print axioms Kasumi.Interaction.end_flux
#print axioms Kasumi.Interaction.zero_pulse
#print axioms Kasumi.Interaction.weak_train
#print axioms Kasumi.Interaction.conservative_train
#print axioms Kasumi.Interaction.interior_train
#print axioms Kasumi.Interaction.slice_train
