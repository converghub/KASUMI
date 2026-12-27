import PressureExactBudget
import PressureExactTrace

/-! Sparse reconstruction shares the original midpoint, acceptance and progress proofs. A strict separation test is still performed at every depth. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork
variable {F : ℝ → ℝ} {o : Reader} {M x : ℝ} {w z : Window} {r : Report} {q : ℚ}

def Enough (x v M : ℝ) (q : ℚ) (n : ℕ) :=
  M/(2:ℝ)^(n+1) < |v-q| ∨
  (gate n ∧ ∃ p d : ℕ, 0<d ∧ x=(p:ℝ)/d ∧ (p+d)^2 < 2^n)

theorem gate_full (o : Reader) (q : ℚ) (w : Window) (h : gate w.depth) :
    (inspectStage o q w).result = stage o q w := by
  unfold inspectStage stage
  dsimp only
  split
  · rfl
  split <;> rfl

theorem gate_accept (he : (inspectStage o q w).result = .inl r) : stage o q w=.inl r := by
  by_cases h : gate w.depth
  · rwa [gate_full o q w h] at he
  simp only [inspectStage,if_neg h] at he
  split at he
  · rename_i hh
    simp only [stage,if_pos hh]
    exact he
  cases he

theorem gate_pending (he : (inspectStage o q w).result = .inr z) :
    ¬complete q (point o w (center w))=true ∧ z=branch w (o (center w)).slope := by
  by_cases h : gate w.depth
  · rw [gate_full o q w h] at he
    have hh := continue_stage o q w z he
    exact ⟨hh.1,hh.2.2⟩
  simp only [inspectStage,if_neg h] at he
  split at he
  · cases he
  exact ⟨by assumption,(Sum.inr.inj he).symm⟩

variable (hc : Calibrated F o M) (hx : x ∈ Domain) (hp : PeakAt F x) (hw : Contains x w)
include hc hx hp hw

theorem gate_step (he : (inspectStage o q w).result=.inr z) :
    Contains x z ∧ z.depth=w.depth+1 := by
  obtain ⟨ha,ht⟩ := gate_pending he
  rw [ht]
  exact ⟨keep_midpoint hc hx hp hw ha,by unfold branch;split <;> rfl⟩

theorem gate_exclusion (he : (inspectStage o q w).result=.inr z) :
    ¬ Enough x (F x) M q w.depth := by
  rintro (hδ|⟨hg,p,d,hd,hr,hh⟩)
  · exact (not_lt.mpr (midpoint_bound hc hx hp hw (gate_pending he).1)) hδ
  rw [gate_full _ _ _ hg] at he
  exact (not_lt.mpr (pending_height hc hx hp hw he hd hr)) hh

theorem gate_certificate (he : (inspectStage o q w).result=.inl r) :
    Certificate F q r ∧ Located o x r ∧ r.window=w := by
  have hh := gate_accept he
  refine ⟨stage_sound hc hx hp hw hh,?_⟩
  rcases (accept_stage _ _ _ _ hh).1 with rfl|rfl
  · exact ⟨⟨hw,center_inside hw,rfl⟩,rfl⟩
  exact ⟨⟨hw,proposed_inside hw,rfl⟩,rfl⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.gate_full
#print axioms Kasumi.PressureExact.gate_accept
#print axioms Kasumi.PressureExact.gate_pending
#print axioms Kasumi.PressureExact.gate_step
#print axioms Kasumi.PressureExact.gate_exclusion
#print axioms Kasumi.PressureExact.gate_certificate
