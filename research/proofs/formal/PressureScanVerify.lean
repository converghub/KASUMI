import PressureScanWorst

namespace Kasumi.PressureScan
open Cut Finset
open Buried Buried.Hermite
variable (o : Data) {a : Buried.Range} (h : On o a)
variable (steps : List ℚ) (η : ℚ)

def candidate (c : ℚ) : Bool :=
  decide ((limitsQ o).1 ≤ c ∧ c ≤ (limitsQ o).2 ∧ checkAll (matrices o) c = .eq)

def course : BuriedFV.QInput := ⟨o.lo,o.hi,steps,o.n⟩

def ready : Bool :=
  decide (BuriedFV.validInput (course o steps) = true ∧
    2 ≤ o.n ∧ 0 ≤ o.s ∧ o.s ≤ T o ∧ 0 ≤ o.ε ∧ 0 < η ∧
    steps.sum=o.t ∧ o.raw 0=4*o.n)

theorem group_accept {n : ℕ} (L : List (Cut.Line ℝ n)) (c : ℝ) :
    group L c = .eq ↔ Kind L c := by
  have hx := group_exact c L
  cases hg : group L c <;> rw [hg] at hx
  · exact ⟨fun h => by contradiction,fun h => (lt_irrefl _ (hx c h)).elim⟩
  · exact ⟨fun _ => hx,fun _ => rfl⟩
  exact ⟨fun h => by contradiction,fun h => (lt_irrefl _ (hx c h)).elim⟩

include h
theorem candidate_exact (c : ℚ) (hn : 0 < o.n) (hs : 0 ≤ o.s) :
    candidate o c = true ↔ Slice a o.n o.s o.ε (realRow o.raw) c := by
  rw [candidate,decide_eq_true_eq,restrict hn (by exact_mod_cast hs : (0:ℝ) ≤ o.s),
     ←system_iff,←exact_system o h,←group_accept,group_real,same_check,Set.mem_Icc,←and_assoc]
  have hl := congrArg Prod.fst (limits_cast o h)
  have hu := congrArg Prod.snd (limits_cast o h)
  simp only [br,start] at hl hu
  rw [←hl,←hu,Rat.cast_le,Rat.cast_le]

theorem witness_valid (c : ℚ) (hn : 0 < o.n) (hs : 0 ≤ o.s)
    (h₀ : o.raw 0=4*o.n) (hc : candidate o c = true)
    (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) :
    ∃ A : Train a, FitsScan D b y α A o.n o.s o.ε (realRow o.raw) ∧ (c:ℝ)=product A := by
  have hr : realRow o.raw 0=4*(o.n:ℝ) := by simp [realRow,h₀]
  exact (slice_iff D b y α hn (by exact_mod_cast hs) hr).mp
    ((candidate_exact o h c hn hs).mp hc)

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.group_accept
#print axioms Kasumi.PressureScan.candidate_exact
#print axioms Kasumi.PressureScan.witness_valid
