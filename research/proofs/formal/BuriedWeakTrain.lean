import BuriedWeakTile

/-! The same laboratory test is applied to every strip of every tile. Absolutely no periodicity of the test or of the pressure sequence is required. -/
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
  (T : Train a) (ξ : ℝ) (t₀ t₁ : ℝ)

abbrev Index (T : Train a) := Fin T.points.length
def site (ξ : ℝ) (k : ℕ) := ξ+4*k+2
def finish (T : Train a) (ξ : ℝ) := ξ+4*T.points.length
def ok (k : Index T) : Admits a (T.points.get k) :=
  T.valid _ (T.points.get_mem k)

def trainVolume :=
  ∑ k : Index T, tile P z i m φ (ok T k) (site ξ k.val) t₀ t₁
def trainPulse :=
  ∑ k : Index T, pairMass P i m φ a (T.points.get k) (site ξ k.val) t₀ t₁

theorem telescope (F : ℝ → ℝ) :
    (∑ k : Index T, (F (site ξ k.val+2) - F (site ξ k.val-2))) =
      F (finish T ξ) - F ξ := by
  let f : ℕ → ℝ := fun k => F (ξ+4*k)
  have he : (∑ k : Index T, (F (site ξ k.val+2) - F (site ξ k.val-2))) =
      ∑ k : Index T, (f (k.val+1) - f k.val) := by
    apply Finset.sum_congr rfl
    intro k _
    have h₁ : site ξ k.val+2 = ξ+4*↑(k.val+1 : ℕ) := by unfold site; push_cast; ring
    rw [h₁,site,add_sub_cancel_right]
  rw [he,Fin.sum_univ_eq_sum_range (fun k => f (k+1)-f k),Finset.sum_range_sub]
  simp [f,finish]

theorem flat_sum (F : ℝ → ℝ) :
    (∑ k : Index T, F (T.points.get k)) = testSum T.points F := by
  rw [testSum,← List.sum_ofFn]
  change (List.ofFn (F ∘ T.points.get)).sum = _
  rw [←List.map_ofFn T.points.get F,List.ofFn_get]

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

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.telescope
#print axioms Kasumi.BuriedWeak.flat_sum
#print axioms Kasumi.BuriedWeak.zero_pulse
#print axioms Kasumi.BuriedWeak.weak_train
#print axioms Kasumi.BuriedWeak.conservative_train
#print axioms Kasumi.BuriedWeak.interior_train
