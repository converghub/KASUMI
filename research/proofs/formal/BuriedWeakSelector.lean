import BuriedWeakQuiet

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

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (k : Index T) (B : Rect) (r : ℝ) (t₀ t₁ : ℝ)

variable {t₀ t₁} (hr : r^2=1) (ht : t₀ < t₁) (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B)
include hr ht hj

theorem missed_track {j : Index T} (hne : j ≠ k) (s : ℝ) (hs : s^2=1) :
    track P (pulseTest P T ξ k B r t₀ t₁) B t₀ t₁ a (T.points.get j) (site ξ j.val) s = 0 := by
  apply integral_zero_on ht.le
  intro t h
  apply across_zero_on
  exact fun u _ => test_off P T ξ k B r t₀ t₁ hne hr s hs (hj h) u

theorem missed_pair {j : Index T} (hne : j ≠ k) :
    pairTrack P (pulseTest P T ξ k B r t₀ t₁) B t₀ t₁ a (T.points.get j) (site ξ j.val) = 0 := by
  rw [pairTrack,missed_track P T ξ k B r hr ht hj hne 1 (by norm_num),
    missed_track P T ξ k B r hr ht hj hne (-1) (by norm_num),add_zero]

theorem opposite_track :
    track P (pulseTest P T ξ k B r t₀ t₁) B t₀ t₁ a (T.points.get k) (site ξ k.val) (-r) = 0 := by
  apply integral_zero_on ht.le
  intro t h
  apply across_zero_on
  exact fun u _ => opposite_plateau P.D _ r B t₀ t₁ (ok T k) (hj h) hr u

include hb
theorem target_track :
    track P (pulseTest P T ξ k B r t₀ t₁) B t₀ t₁ a (T.points.get k) (site ξ k.val) r = 1 := by
  rw [←shape_integral hb ht]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.le]
  intro t h
  apply across_eq
  exact fun u => exact_plateau P.D _ r B t₀ t₁ (ok T k) (hj h) hr u

theorem target_pair :
    pairTrack P (pulseTest P T ξ k B r t₀ t₁) B t₀ t₁ a (T.points.get k) (site ξ k.val) = 1 := by
  have h₁ := target_track P T ξ k B r hr ht hj hb
  have h₂ := opposite_track P T ξ k B r hr ht hj
  unfold pairTrack
  rcases sq_eq_one_iff.mp hr with h|h <;> subst r
  · rw [h₁,h₂,add_zero]
  rw [neg_neg] at h₂
  rw [h₁,h₂,zero_add]

theorem select_sheet (κ : ℝ → ℝ) :
    singular P (pulseTest P T ξ k B r t₀ t₁) B T ξ t₀ t₁ κ = κ (T.points.get k) := by
  unfold singular
  rw [Finset.sum_eq_single k,target_pair P T ξ k B r hr ht hj hb,mul_one]
  · intro j _ hne
    rw [missed_pair P T ξ k B r hr ht hj hne,mul_zero]
  simp

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.missed_track
#print axioms Kasumi.BuriedWeak.missed_pair
#print axioms Kasumi.BuriedWeak.opposite_track
#print axioms Kasumi.BuriedWeak.target_track
#print axioms Kasumi.BuriedWeak.target_pair
#print axioms Kasumi.BuriedWeak.select_sheet
