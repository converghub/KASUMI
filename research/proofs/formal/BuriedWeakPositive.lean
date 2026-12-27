import BuriedWeakBalance

/-! Strictly positive entropy production and irreversible energy weights on each shock sheet. Nonnegative tests need a sign only on the physical observation tube. -/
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

variable (i : I) (m : Kind) (φ : Test4) (B : Rect)

def InBox (t X : ℝ) (u : Cross) :=
  X ∈ Icc (ξ+P.D*t) (finish T ξ+P.D*t) ∧
  u.1 ∈ Icc B.y₀ B.y₁ ∧ u.2 ∈ Icc B.z₀ B.z₁

def PositiveOn (t₀ t₁ : ℝ) :=
  ∀ t ∈ Icc t₀ t₁, ∀ X u, InBox P T ξ B t X u → 0 ≤ φ.val ((t,X),u)

theorem width_nonnegative (t : ℝ) : ξ+P.D*t ≤ finish T ξ+P.D*t := by
  unfold finish
  have hn := Nat.cast_nonneg (α:=ℝ) T.points.length
  linarith

theorem track_inside (k : Index T) (ht : t ∈ times a) (r : ℝ) (hr : r^2=1) :
    lab P.D (site ξ k.val) r t (core a (T.points.get k) t) ∈
      Icc (ξ+P.D*t) (finish T ξ+P.D*t) := by
  have hl := boundary_order ξ k.val 0 (Nat.zero_le _) P.D t
  have hu := boundary_order ξ T.points.length (k.val+1) k.isLt P.D t
  rw [first_boundary,←edge_left] at hl
  rw [←edge_right] at hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ordered (ok T k) ht
  have lo : 0 < core a (T.points.get k) t := h₁
  have hi : core a (T.points.get k) t < 2 := (h₂.trans h₃).trans h₄
  unfold lab finish
  unfold boundary at hu
  rcases sq_eq_one_iff.mp hr with he|he <;> rw [he] <;> constructor <;> linarith

theorem generated_pos (h : Admits a p) : 0 < generated i p := by
  let L : I → ℝ := fun _ => 0
  have hl : ∀ i, 0 ≤ L i := fun _ => le_rfl
  have he : (1:ℝ)^2=1 := by norm_num
  rw [←jump_entropy (t:=0) h 0 (fun _ => 0) 0 0 1 he L hl i]
  exact sub_pos.mpr ((through h 0 (fun _ => 0) 0 0 1 he L hl 0).entropy i)

theorem irreversible_pos (h : Admits a p) : 0 < irreversible i p := by
  have hs := sub_pos.mpr (strong h)
  have hp := positive h
  have hj := SlipShock.j_pos i
  unfold irreversible rate
  positivity

theorem source_production (z : ℝ) :
    source (g P.L P.hL) (value P.D P.b z w t x) (w.ux t x) i .entropy =
      (j i*coeff (w.a t)*w.a t^2/2)/(w.p/w.ρ t) := by
  simp only [source,value,conduction,sub_zero,heat_share,thermal]

theorem source_nonnegative (z : ℝ) :
    0 ≤ source (g P.L P.hL) (value P.D P.b z w t x) (w.ux t x) i .entropy := by
  rw [source_production]
  have h₁ := SlipShock.j_pos i
  have h₂ := coeff_pos (w.a t)
  have h₃ := w.pressure
  have h₄ := w.density t
  positivity

variable {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
    (hp : PositiveOn P T ξ φ B t₀ t₁)
include ht hj hp

theorem track_nonnegative (k : Index T) (r : ℝ) (hr : r^2=1) :
    0 ≤ track P φ B t₀ t₁ a (T.points.get k) (site ξ k.val) r :=
  intervalIntegral.integral_nonneg ht fun t h =>
    across_nonneg B fun y hy z hz =>
      hp t h _ (y,z) ⟨track_inside P T ξ k (hj h) r hr,hy,hz⟩

theorem singular_positive {κ : ℝ → ℝ} (hκ : ∀ p, Admits a p → 0 ≤ κ p) :
    0 ≤ singular P φ B T ξ t₀ t₁ κ :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hκ _ (ok T k))
    (add_nonneg (track_nonnegative P T ξ φ B ht hj hp k 1 (by norm_num))
      (track_nonnegative P T ξ φ B ht hj hp k (-1) (by norm_num)))

theorem entropy_sheets :
    0 ≤ pulses P i .entropy φ B T ξ t₀ t₁ :=
  singular_positive P T ξ φ B ht hj hp (fun _ h => (generated_pos i h).le)

theorem heat_sheets :
    0 ≤ singular P φ B T ξ t₀ t₁ (irreversible i) :=
  singular_positive P T ξ φ B ht hj hp (fun _ h => (irreversible_pos i h).le)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.width_nonnegative
#print axioms Kasumi.BuriedWeak.track_inside
#print axioms Kasumi.BuriedWeak.generated_pos
#print axioms Kasumi.BuriedWeak.irreversible_pos
#print axioms Kasumi.BuriedWeak.source_production
#print axioms Kasumi.BuriedWeak.source_nonnegative
#print axioms Kasumi.BuriedWeak.track_nonnegative
#print axioms Kasumi.BuriedWeak.singular_positive
#print axioms Kasumi.BuriedWeak.entropy_sheets
#print axioms Kasumi.BuriedWeak.heat_sheets
