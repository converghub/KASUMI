import InteractionAverage
import InteractionTracks
import InteractionBoundary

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

variable (P : FlowData) (i : I) (m : Kind) (φ : Test4) (B : Rect) (T : Buried.Train a)
    (ξ t₀ t₁ : ℝ)

def endRate (t z : ℝ) := stream (ray P.D) (g P.L P.hL i)
  (outside P t z 1 i) m

def endFlux (t₀ t₁ ξ : ℝ) :=
  ∫ t in t₀..t₁, BuriedWeak.across B (fun u => endRate P i m t u.2 * φ.val ((t,ξ+P.D*t),u))

def throughEnds :=
  endFlux P i m φ B t₀ t₁ (finish T ξ) - endFlux P i m φ B t₀ t₁ ξ

theorem relative_lab (t z : ℝ) :
    endRate P i m t z =
      let q := outside P t z 1 i
      stream (ray 0) (g P.L P.hL i) q m - P.D*stream (EulerRay.time V) (g P.L P.hL i) q m :=
  eq_sub_of_add_eq (lab_flux ..)




theorem end_product_continuous :
    Continuous fun q : Cross × ℝ =>
      endRate P i m q.2 q.1.2 * φ.val ((q.2,ξ+P.D*q.2),q.1) := by
  have h := flux_cont P (far_cont 1) (continuous_snd (X:=Cross) (Y:=ℝ))
    (continuous_const (y:=(1:ℝ)*2)) continuous_fst.snd (ray P.D) i m
  exact h.mul ((test_cont φ).comp ((continuous_snd.prodMk
    (continuous_const.add (continuous_const.mul continuous_snd))).prodMk continuous_fst))

theorem end_continuous :
    Continuous fun u : Cross => external P u.2 i m (restrict φ u) t₀ t₁ ξ :=
  parameter (f:=fun u t => endRate P i m t u.2 * φ.val ((t,ξ+P.D*t),u))
    (end_product_continuous P i m φ ξ) t₀ t₁

theorem end_average :
    BuriedWeak.across B (fun u => external P u.2 i m (restrict φ u) t₀ t₁ ξ) =
      endFlux P i m φ B t₀ t₁ ξ :=
  across_oriented B (f:=fun u t => endRate P i m t u.2 * φ.val ((t,ξ+P.D*t),u))
    (end_product_continuous P i m φ ξ) t₀ t₁

variable {t₀ t₁} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include ht hj

theorem box_balance :
    foldTrain P T ξ (onWindow P.D (net P i m φ B) (inventory P i m φ B) t₀ t₁) +
      pulses P i m φ B T ξ t₀ t₁ = throughEnds P i m φ B T ξ t₀ t₁ := by
  rw [←average_volume P i m φ B t₀ t₁,←average_pulses,throughEnds,
    ←end_average P i m φ B _ t₀ t₁,←end_average P i m φ B _ t₀ t₁,
    ←across_add B (volume_continuous P i m φ t₀ t₁ T ξ)
      (pulses_continuous P i m φ T ξ t₀ t₁),
    ←across_sub B (end_continuous P i m φ _ t₀ t₁) (end_continuous P i m φ _ t₀ t₁)]
  exact across_eq B fun u => weak_train P u.2 i m (restrict φ u) T ξ ht hj

end Kasumi.Interaction
#print axioms Kasumi.Interaction.relative_lab
#print axioms Kasumi.Interaction.end_product_continuous
#print axioms Kasumi.Interaction.end_continuous
#print axioms Kasumi.Interaction.end_average
#print axioms Kasumi.Interaction.box_balance
