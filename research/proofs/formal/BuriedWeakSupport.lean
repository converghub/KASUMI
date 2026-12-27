import BuriedWeakLocalTest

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

def pulseTest := oneFace P.D (site ξ k.val) r B t₀ t₁ a

theorem close_support {c D X : ℝ} (hr : r^2=1) (u : Cross)
    (hn : (oneFace D c r B t₀ t₁ a).val ((t,X),u) ≠ 0) :
    c+D*t-1/2 < X ∧ X < c+D*t+1/2 := by
  have h₁ : ¬(r*(X-(c+D*t)) ≤ 0 ∨ 1/2 ≤ r*(X-(c+D*t))) := by
    intro h
    apply hn
    simp only [oneFace,cutoff_off a h,mul_zero]
  push_neg at h₁
  rcases sq_eq_one_iff.mp hr with he|he <;> rw [he] at h₁ <;> constructor <;> linarith

theorem site_bounds (t : ℝ) :
    ξ+P.D*t ≤ site ξ k.val+P.D*t-2 ∧ site ξ k.val+P.D*t+2 ≤ finish T ξ+P.D*t := by
  rw [edge_left,edge_right]
  constructor
  · rw [←first_boundary]
    exact boundary_order ξ _ _ (Nat.zero_le _) _ _
  exact boundary_order ξ _ _ k.isLt _ _

theorem test_trace (hr : r^2=1) :
    ZeroTrace P T ξ (pulseTest P T ξ k B r t₀ t₁) B t₀ t₁ := by
  constructor
  · intro t ht X _ u _
    simp only [pulseTest,oneFace,shape,weight_zero ht,zero_mul]
  · intro t _ u _
    have hb := site_bounds P T ξ k t
    constructor
    · by_contra h
      have hs := close_support B r t₀ t₁ hr u h
      linarith
    by_contra h
    have hs := close_support B r t₀ t₁ hr u h
    linarith
  · intro t _ X _ z _
    simp [pulseTest,oneFace,shape,weight]
  intro t _ X _ y _
  simp [pulseTest,oneFace,shape,weight]

theorem test_positive : PositiveOn P T ξ (pulseTest P T ξ k B r t₀ t₁) B t₀ t₁ := by
  intro t h X u hu
  exact mul_nonneg (mul_nonneg (mul_nonneg (weight_nonnegative h)
    (weight_nonnegative hu.2.1)) (weight_nonnegative hu.2.2)) (cutoff_nonneg _ _)

theorem sites_apart {j : Index T} (hne : j ≠ k) :
    site ξ j.val + 4 ≤ site ξ k.val ∨ site ξ k.val + 4 ≤ site ξ j.val := by
  unfold site
  have hv : j.val ≠ k.val := fun hh => hne (Fin.ext hh)
  rcases lt_or_gt_of_ne hv with h|h
  · left
    have h₁ : (j.val:ℝ)+1 ≤ (k.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  right
  have h₁ : (k.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  linarith

theorem test_off {j : Index T} (hne : j ≠ k) (hr : r^2=1)
    (s : ℝ) (hs : s^2=1) (ht : t ∈ times a) (u : Cross) :
    (pulseTest P T ξ k B r t₀ t₁).val
      ((t,lab P.D (site ξ j.val) s t (core a (T.points.get j) t)),u) = 0 := by
  by_contra h
  have hh := close_support B r t₀ t₁ hr u h
  have hn := narrow (ok T j) ht
  have h₁ := window_pos a
  unfold lab at hh
  rcases sites_apart T ξ k hne with he|he <;>
    rcases sq_eq_one_iff.mp hs with h₂|h₂ <;> rw [h₂] at hh <;> linarith

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.close_support
#print axioms Kasumi.BuriedWeak.site_bounds
#print axioms Kasumi.BuriedWeak.test_trace
#print axioms Kasumi.BuriedWeak.test_positive
#print axioms Kasumi.BuriedWeak.sites_apart
#print axioms Kasumi.BuriedWeak.test_off
