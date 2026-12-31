import ImpactPiolaSource

/-! Tests on the two physical strips may take nonzero values on the
shared lip. Equality of their traces cancels that face. The two streams
can be tested independently. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (i : Bool) {φ : Bool → Scalar}

theorem outer_ends (hs : OuterZero w φ) (b : Bool) : EndsOff w (φ b) := by
  intro z hz
  apply hs b
  rcases hz with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr (.inr (.inl h)))

theorem joined_sides (a e : ℝ) (l r : Line) (C : Bool → Current) (hc : Joined φ)
    (hl : ∀ z, C false 2 (lip false z) = C true 2 (lip true z)) :
    (both fun b => walls a e l r (test (φ b) (C b))) =
    both fun b => Second.exposed a e l r b (C b) (φ b) := by
  rw [both,both,Second.exposed_split a e l r false,Second.exposed_split a e l r true]
  simp only [sign,Bool.false_eq_true,if_false,if_true,lip_side_eq l r hc hl]
  ring

theorem joined_off (hs : OuterZero w φ) (hc : Joined φ) (C : Bool → Current)
    (hl : ∀ z, C false 2 (lip false z) = C true 2 (lip true z))
    (a e : ℝ) (l r : Line) :
    (both fun b => walls a e l r (test (φ b) (C b))) = 0 := by
  have he (b : Bool) : Second.Clear b (φ b) :=
    fun z hz => hs b z (.inr (.inr (.inr (.inr hz))))
  rw [joined_sides _ _ _ _ _ hc hl,both,Second.exposed_zero (he false),
    Second.exposed_zero (he true),add_zero]

theorem joined_traces (hs : OuterZero w φ) (hc : Joined φ) (C E : Bool → Current)
    (cl : ∀ z, C false 2 (lip false z) = C true 2 (lip true z))
    (el : ∀ z, E false 2 (lip false z) = E true 2 (lip true z)) :
    (both fun b => traces w (C b) (E b) (φ b)) =
      -(both fun b => leftEnd w (C b) (E b) (φ b)) := by
  have h₀ := joined_off w hs hc C cl w.start S.arrive (still S.depth) (still w.right)
  have h₁ := joined_off w hs hc E el S.arrive w.finish (aligned S) (waveLine S)
  have h₂ := joined_off w hs hc C cl S.arrive w.finish (waveLine S) (still w.right)
  simp only [both,traces_off w (outer_ends w hs false),traces_off w (outer_ends w hs true),
    transverse] at h₀ h₁ h₂ ⊢
  linear_combination h₀ + h₁ + h₂

variable (h : S.Oriented) (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hs : OuterZero w φ) (hc : Joined φ)
include h hp hs hc

theorem joined_constraint (A : Axis) :
    -(both fun b => ∫ z in w.box, ∑ k, solidColumn d w b i A k z * dx k (φ b) z) =
      (both fun b => wallTest w (φ b)) * charge S A := by
  have he := joined_traces w hs hc (fun b => column (plate d S.solid 0 b) A)
    (fun b => column (plate d S.solid S.speed b) A)
    (plate_lip_column d S.solid 0 A 2) (plate_lip_column d S.solid S.speed A 2)
  have eq (b : Bool) := (field_column d w b i h (hp b) A).identity
  simp only [both,eq] at he ⊢
  rw [he,neg_neg,(column_ends d w false h A _).2,(column_ends d w true h A _).2,add_mul]

theorem joined_evolution (j A : Axis) :
    -(both fun b => ∫ z in w.box, ∑ k, solidEvolution d w b i j A k z * dx k (φ b) z) =
      (both fun b => wallMotion d w b j (φ b)) * -charge S A := by
  have he := joined_traces w hs hc (fun b => evolution (plate d S.solid 0 b) j A)
    (fun b => evolution (plate d S.solid S.speed b) j A)
    (plate_lip_evolution d S.solid 0 j A 2) (plate_lip_evolution d S.solid S.speed j A 2)
  have eq (b : Bool) := (field_evolution d w b i h (hp b) j A).identity
  simp only [both,eq] at he ⊢
  rw [he,neg_neg,(evolution_ends d w false h j A _).2,(evolution_ends d w true h j A _).2,
    add_mul]

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.outer_ends
#print axioms Kasumi.Impact.Piola.joined_sides
#print axioms Kasumi.Impact.Piola.joined_off
#print axioms Kasumi.Impact.Piola.joined_traces
#print axioms Kasumi.Impact.Piola.joined_constraint
#print axioms Kasumi.Impact.Piola.joined_evolution
