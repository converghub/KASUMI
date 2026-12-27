import BuriedWeakRange

/-! Separate sharp radii for irreversible heating and signed work. Their sum equals the sharp joint radius. Both extrema occur on the same two admissible pressure lists. -/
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

variable (P : Setup) (a : Range) (ξ : ℝ) (B : Rect) (r : ℝ) {t₀ t₁ : ℝ} (i : I)
    {n : ℕ} (s ε : Fin n → ℝ)

def heatRadius (t : ℝ) :=
  (trueHeat t (upperList P a i s ε)-trueHeat t (lowerList P a i s ε))/2

def workRadius (t : ℝ) :=
  (trueWork t (upperList P a i s ε)-trueWork t (lowerList P a i s ε))/2

theorem radii_add (t : ℝ) :
    heatRadius P a i s ε t + workRadius P a i s ε t = totalRadius P a i s ε t := by
  have he := extent_of_totals P a i s ε t
  unfold combined at he
  unfold heatRadius workRadius
  linarith

variable (h : ∀ k, compatible a P.L i (s k) (ε k))
include h

theorem upper_feasible :
    ∀ k, feasible a P.L i (s k) (ε k) (upperList P a i s ε k) :=
  fun k => feasible_decode a P.L i _ _ (right_mem_Icc.mpr (h k))

theorem lower_feasible :
    ∀ k, feasible a P.L i (s k) (ε k) (lowerList P a i s ε k) :=
  fun k => feasible_decode a P.L i _ _ (left_mem_Icc.mpr (h k))

variable (hc : Continuous P.b) (hr : r^2=1) (ht : t₀ < t₁)
    (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B)
include hc hr ht hj hb

variable (hy : t ∈ times a)
include hy

theorem exact_ranges :
    ExactRange (possible P a ξ B r i s ε t₀ t₁) (trueHeat t)
      (lowerList P a i s ε) (upperList P a i s ε) ∧
    ExactRange (possible P a ξ B r i s ε t₀ t₁) (trueWork t)
      (lowerList P a i s ε) (upperList P a i s ε) := by
  have hiff := possible_iff P a ξ B r i s ε hc hr ht hj hb
  have hl := lower_feasible P a i s ε h
  have hu := upper_feasible P a i s ε h
  have h₁ := (hiff _).mpr hl
  have h₂ := (hiff _).mpr hu
  have h₃ (p : Fin n → ℝ) (hp : possible P a ξ B r i s ε t₀ t₁ p) :=
    fun k => (feasible_char a P.L i (s k) (ε k) (p k)).mp ((hiff _).mp hp k)
  have left (p : Fin n → ℝ) (hp : possible P a ξ B r i s ε t₀ t₁ p) :
      trueHeat t (lowerList P a i s ε) ≤ trueHeat t p ∧
      trueWork t (lowerList P a i s ε) ≤ trueWork t p := by
    apply totals_mono t hy.1 (a:=a)
    intro k
    refine ⟨(hl k).1,((hiff _).mp hp k).1,(output_strict P.L i).le_iff_le.mp ?_⟩
    rw [lowerList,output_left]
    exact (h₃ p hp k).1
  have right (p : Fin n → ℝ) (hp : possible P a ξ B r i s ε t₀ t₁ p) :
      trueHeat t p ≤ trueHeat t (upperList P a i s ε) ∧
      trueWork t p ≤ trueWork t (upperList P a i s ε) := by
    apply totals_mono t hy.1 (a:=a)
    intro k
    refine ⟨((hiff _).mp hp k).1,(hu k).1,(output_strict P.L i).le_iff_le.mp ?_⟩
    rw [upperList,output_left]
    exact (h₃ p hp k).2
  exact ⟨⟨h₁,h₂,fun p hp => ⟨(left p hp).1,(right p hp).1⟩⟩,
    ⟨h₁,h₂,fun p hp => ⟨(left p hp).2,(right p hp).2⟩⟩⟩

theorem sharp_heat :
    IsLeast {R : ℝ | ∃ H : ℝ, ∀ p, possible P a ξ B r i s ε t₀ t₁ p → |H-trueHeat t p| ≤ R}
      (heatRadius P a i s ε t) :=
  midpoint_minimax (exact_ranges P a ξ B r i s ε h hc hr ht hj hb hy).1

theorem sharp_work :
    IsLeast {R : ℝ | ∃ W : ℝ, ∀ p, possible P a ξ B r i s ε t₀ t₁ p → |W-trueWork t p| ≤ R}
      (workRadius P a i s ε t) :=
  midpoint_minimax (exact_ranges P a ξ B r i s ε h hc hr ht hj hb hy).2

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.radii_add
#print axioms Kasumi.BuriedWeak.upper_feasible
#print axioms Kasumi.BuriedWeak.lower_feasible
#print axioms Kasumi.BuriedWeak.exact_ranges
#print axioms Kasumi.BuriedWeak.sharp_heat
#print axioms Kasumi.BuriedWeak.sharp_work
