import TransferNormalizer

/-! The rational programs agree exactly with all corresponding real formulas, including the terminating comparison on a positive companion root. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

variable {o e : ℝ}
variable {F : Subfield ℝ}
variable {q : ι → Channel ℝ}
variable {B₀ r₀ d₀ e₀ : ℚ}

def companion (N : ℕ) (B r : ℚ) : Cut.Vec ℚ N := fun j => value N B r j.val

theorem rational_norm (N : ℕ) (B r : ℚ) :
    (normGap (R:=ℚ) N B r:ℝ)=normGap N (B:ℝ) (r:ℝ) := by simp [normGap]

theorem rational_value (N : ℕ) (B r : ℚ) (j : ℕ) :
    (value (R:=ℚ) N B r j:ℝ)=value N (B:ℝ) (r:ℝ) j := by simp [value,rational_norm]

theorem root_correct (hB : 0<(B₀:ℝ)) (hd : 0<d) (hr : (r₀:ℝ)=heatGap (n+1) (B₀:ℝ) d) :
    Ray.Root (companion (n+1) B₀ r₀) d := by
  refine ⟨hd,fun i => ?_,?_⟩
  · have hp : 0 < normGap (n+1) B₀ r₀ := by
      have hh := norm_pos (Nat.succ_pos n) hB hd
      rw [←hr,←rational_norm] at hh
      exact_mod_cast hh
    have hb : 0<B₀ := by exact_mod_cast hB
    unfold companion value;positivity
  unfold Ray.score Ray.powerVec companion
  rw [Fin.sum_univ_eq_sum_range (fun j => (value (R:=ℚ) (n+1) B₀ r₀ j:ℝ)*d⁻¹^j)]
  simp_rw [rational_value,hr]
  exact score_eq (by omega) hB hd

theorem rational_gain (N k j : ℕ) (s : ℚ) :
    (gain (R:=ℚ) N k s j:ℝ)=gain N k (s:ℝ) j := by simp [gain]

theorem rational_sense (N k : ℕ) (s d : ℚ) :
    (sense (R:=ℚ) N k s d:ℝ)=sense N k (s:ℝ) (d:ℝ) := by simp [sense,rational_gain]

theorem rational_state (N : ℕ) (B d : ℚ) :
    ((state B d N).1:ℝ)=(state (B:ℝ) (d:ℝ) N).1 ∧
    ((state B d N).2:ℝ)=(state (B:ℝ) (d:ℝ) N).2 := by
  induction N with
  | zero => simp [state]
  | succ n ih => simp [state,ih.1,ih.2]

theorem rational_gap (N : ℕ) (B d : ℚ) :
    (heatGap (R:=ℚ) N B d:ℝ)=heatGap N (B:ℝ) (d:ℝ) := by simp [heatGap,(rational_state N B d).1]

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.rational_norm
#print axioms Kasumi.Buried.Moment.Higher.Transfer.rational_value
#print axioms Kasumi.Buried.Moment.Higher.Transfer.root_correct
#print axioms Kasumi.Buried.Moment.Higher.Transfer.rational_gain
#print axioms Kasumi.Buried.Moment.Higher.Transfer.rational_sense
#print axioms Kasumi.Buried.Moment.Higher.Transfer.rational_state
#print axioms Kasumi.Buried.Moment.Higher.Transfer.rational_gap
