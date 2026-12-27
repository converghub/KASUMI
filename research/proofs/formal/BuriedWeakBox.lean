import BuriedWeakTracks

/-! An arbitrary four-variable test function with all spatial faces present. The spatial partition is removed in the next step. -/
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

variable (P : Setup) (i : I) (m : Kind) (φ : Test4) (B : Rect) (T : Train a)
    (ξ t₀ t₁ : ℝ)

def endRate (t z : ℝ) := stream (ray P.D) (g P.L P.hL i)
  (state (thin_pos t) zero_lt_one P.D (P.b z) (amp t) i) m

def endFlux (t₀ t₁ ξ : ℝ) :=
  ∫ t in t₀..t₁, BuriedWeak.across B (fun u => endRate P i m t u.2 * φ.val ((t,ξ+P.D*t),u))

def throughEnds :=
  endFlux P i m φ B t₀ t₁ (finish T ξ) - endFlux P i m φ B t₀ t₁ ξ

theorem relative_lab (t z : ℝ) :
    endRate P i m t z =
      let q := state (thin_pos t) zero_lt_one P.D (P.b z) (amp t) i
      stream (ray 0) (g P.L P.hL i) q m - P.D*stream (EulerRay.time V) (g P.L P.hL i) q m :=
  eq_sub_of_add_eq (lab_flux ..)

variable {P} (hc : Continuous P.b)
include hc

theorem end_product_continuous :
    Continuous fun q : Cross × ℝ =>
      endRate P i m q.2 q.1.2 * φ.val ((q.2,ξ+P.D*q.2),q.1) := by
  have h := flux_cont hc (global_ambient 1) (continuous_snd (X:=Cross) (Y:=ℝ))
    (continuous_const (y:=(1:ℝ)*2)) continuous_fst.snd (ray P.D) i m
  simp only [exterior] at h
  exact h.mul ((test_cont φ).comp ((continuous_snd.prodMk
    (continuous_const.add (continuous_const.mul continuous_snd))).prodMk continuous_fst))

theorem end_continuous :
    Continuous fun u : Cross => external P u.2 i m (restrict φ u) t₀ t₁ ξ :=
  parameter (f:=fun u t => endRate P i m t u.2 * φ.val ((t,ξ+P.D*t),u))
    (end_product_continuous i m φ ξ hc) t₀ t₁

theorem end_average :
    BuriedWeak.across B (fun u => external P u.2 i m (restrict φ u) t₀ t₁ ξ) =
      endFlux P i m φ B t₀ t₁ ξ :=
  across_oriented B (f:=fun u t => endRate P i m t u.2 * φ.val ((t,ξ+P.D*t),u))
    (end_product_continuous i m φ ξ hc) t₀ t₁

variable {t₀ t₁} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include ht hj

theorem box_balance :
    foldTrain P T ξ (onWindow P.D (net P i m φ B) (inventory P i m φ B) t₀ t₁) +
      pulses P i m φ B T ξ t₀ t₁ = throughEnds P i m φ B T ξ t₀ t₁ := by
  rw [←average_volume hc i m φ B t₀ t₁,←average_pulses,throughEnds,
    ←end_average i m φ B _ t₀ t₁ hc,←end_average i m φ B _ t₀ t₁ hc,
    ←across_add B (volume_continuous hc i m φ t₀ t₁ T ξ)
      (pulses_continuous P i m φ T ξ t₀ t₁),
    ←across_sub B (end_continuous i m φ _ t₀ t₁ hc) (end_continuous i m φ _ t₀ t₁ hc)]
  exact across_eq B fun u => weak_train P u.2 i m (restrict φ u) T ξ ht hj

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.relative_lab
#print axioms Kasumi.BuriedWeak.end_product_continuous
#print axioms Kasumi.BuriedWeak.end_continuous
#print axioms Kasumi.BuriedWeak.end_average
#print axioms Kasumi.BuriedWeak.box_balance
