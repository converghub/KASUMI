import InteractionBalance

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

open MeasureTheory
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)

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

theorem generated_pos (h : Admits a p) : 0 < generated i p t := by
  let L : I → ℝ := fun _ => 0
  have hl : ∀ i, 0 ≤ L i := fun _ => le_rfl
  have he : (1:ℝ)^2=1 := by norm_num
  rw [←jump_entropy (t:=t) h 0 0 0 0 1 he L hl i]
  exact sub_pos.mpr ((through h 0 0 0 0 1 he L hl t).entropy i)

theorem irreversible_pos (h : Admits a p) : 0 < irreversible i p t := by
  have hs := sub_pos.mpr (strong h)
  have hp := Buried.positive h
  have hc := thin_pos t
  have hj := SlipShock.j_pos i
  unfold irreversible rate
  positivity

theorem source_nonnegative (z : ℝ) :
    0 ≤ rhs (g P.L P.hL) (value P.D P.B z w t x) (w.base.ux t x+thin t) i .entropy := by
  simp only [rhs,value,conduction,thermal,sub_zero]
  exact div_nonneg (PhaseDrag.nonnegative _ (auto_law _) i)
    (div_pos (pressure_pos w t) (density_pos w t)).le

variable {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
    (hp : PositiveOn P T ξ φ B t₀ t₁)
include ht hj hp

theorem track_nonnegative {κ : ℝ → ℝ → ℝ}
    (hκ : ∀ p, Admits a p → ∀ t, 0 ≤ κ p t) (k : Index T) (r : ℝ) (hr : r^2=1) :
    0 ≤ track P φ B t₀ t₁ κ a (T.points.get k) (site ξ k.val) r :=
  intervalIntegral.integral_nonneg ht fun t h => mul_nonneg (hκ _ (ok T k) t)
    (across_nonneg B fun y hy z hz =>
      hp t h _ (y,z) ⟨track_inside P T ξ k (hj h) r hr,hy,hz⟩)

theorem singular_positive {κ : ℝ → ℝ → ℝ} (hκ : ∀ p, Admits a p → ∀ t, 0 ≤ κ p t) :
    0 ≤ singular P φ B T ξ t₀ t₁ κ :=
  Finset.sum_nonneg fun k _ =>
    add_nonneg (track_nonnegative P T ξ φ B ht hj hp hκ k 1 (by norm_num))
      (track_nonnegative P T ξ φ B ht hj hp hκ k (-1) (by norm_num))

theorem entropy_sheets :
    0 ≤ pulses P i .entropy φ B T ξ t₀ t₁ :=
  singular_positive P T ξ φ B ht hj hp (κ:=generated i) (fun _ h _ => (generated_pos i h).le)

theorem heat_sheets :
    0 ≤ singular P φ B T ξ t₀ t₁ (irreversible i) :=
  singular_positive P T ξ φ B ht hj hp (fun _ h _ => (irreversible_pos i h).le)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.width_nonnegative
#print axioms Kasumi.Interaction.track_inside
#print axioms Kasumi.Interaction.generated_pos
#print axioms Kasumi.Interaction.irreversible_pos
#print axioms Kasumi.Interaction.source_nonnegative
#print axioms Kasumi.Interaction.track_nonnegative
#print axioms Kasumi.Interaction.singular_positive
#print axioms Kasumi.Interaction.entropy_sheets
#print axioms Kasumi.Interaction.heat_sheets
