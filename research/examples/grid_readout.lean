import grid_ledger
import grid_integer_upper

/-! A finite rational readout. Only the positive square roots are rounded,
and always outwards. The sign of the archived residual is the sign in
the momentum equation, so the stopped thermal reading subtracts its work. -/

namespace Kasumi.Grid

structure Readout where
  targetShock : ℚ
  targetSlack : ℚ
  chosenShock : ℚ
  chosenSlack : ℚ
  sampled : ℚ
  targetHeat : Fin 4 → ℚ
  chosenHeat : Fin 4 → ℚ
  midHeat : Fin 4 → ℚ
  targetCost : ℚ
  chosenCost : ℚ
  cap : ℚ
  residual : ℚ
  same : Bool

namespace Readout
variable (s : Readout)

def sum4 (v : Fin 4 → ℚ) := v 0 + v 1 + v 2 + v 3

def total := s.targetShock + sum4 s.targetHeat
def space := s.chosenShock + sum4 s.chosenHeat
def time := s.sampled + sum4 s.midHeat
def stopped := s.time - s.residual

def values : Fin 8 → ℚ :=
  ![s.targetShock,s.targetHeat 0,s.targetHeat 1,s.targetHeat 2,s.targetHeat 3,
    s.space-s.total,s.time-s.space,-s.residual]

def allowance (bits : ℕ) (a b : ℚ) :=
  Integer.Sparse.upper bits (2*a)*b + b*b/2

def totalBar (bits : ℕ) :=
  s.targetSlack + allowance bits (sum4 s.targetHeat) s.targetCost

def spaceBar (bits : ℕ) :=
  s.chosenSlack + allowance bits (sum4 s.chosenHeat) s.chosenCost

def solverBar (bits : ℕ) :=
  allowance bits (sum4 s.midHeat) s.cap

def bars (bits : ℕ) : Fin 8 → ℚ :=
  ![s.targetSlack,
    allowance bits (s.targetHeat 0) s.targetCost,
    allowance bits (s.targetHeat 1) s.targetCost,
    allowance bits (s.targetHeat 2) s.targetCost,
    allowance bits (s.targetHeat 3) s.targetCost,
    if s.same then 0 else s.totalBar bits + s.spaceBar bits,
    s.spaceBar bits + s.solverBar bits,
    s.solverBar bits]

def netError (bits : ℕ) := |s.total-s.stopped| + s.totalBar bits

def good : Prop :=
  0 ≤ s.targetCost ∧ 0 ≤ s.chosenCost ∧ 0 ≤ s.cap ∧
  (∀ k, 0 ≤ s.targetHeat k) ∧ (∀ k, 0 ≤ s.chosenHeat k) ∧ (∀ k, 0 ≤ s.midHeat k)

/-- A sign check on the scalar arguments of each outward square root.
This does not replace the consistency check on the entire ledger. -/
def signDecision : Decidable s.good := by
  unfold good
  infer_instance

def check : Bool := @decide s.good s.signDecision

theorem check_iff : s.check = true ↔ s.good :=
  @decide_eq_true_iff s.good s.signDecision

noncomputable def ledger : Ledger :=
  ⟨⟨s.targetShock,fun k => (s.targetHeat k : ℝ)⟩,
    ⟨s.chosenShock + ∑ k, (s.chosenHeat k : ℝ),
     s.sampled + ∑ k, (s.midHeat k : ℝ),
     s.stopped⟩⟩

noncomputable def widths : General.Readouts :=
  ⟨s.chosenSlack + bar (∑ k, (s.chosenHeat k : ℝ)) s.chosenCost,
   bar (∑ k, (s.midHeat k : ℝ)) s.cap, 0⟩

theorem signed : ∑ i, s.values i = s.stopped := by
  simp [values,Fin.sum_univ_succ,total,sum4,stopped]
  ring

theorem sum4_eq (f : Fin 4 → ℚ) : (sum4 f:ℝ) = ∑ i, (f i:ℝ) := by
  simp [sum4,Fin.sum_univ_succ,add_assoc]

theorem total_eq : (s.total:ℝ) = s.ledger.target.total := by
  simp [total,ledger,HeatLoad.total,sum4_eq]

theorem values_eq (i : Fin 8) : (s.values i:ℝ) = s.ledger.values i := by
  fin_cases i <;>
    simp [values,ledger,Ledger.values,HeatLoad.six,Validation.Heat.assemble,
      HeatLoad.total,total,space,stopped,time,sum4_eq,sub_eq_add_neg]
  ring

theorem allowance_le (bits : ℕ) (a b : ℚ) (hb : 0 ≤ b) :
    bar a b ≤ (allowance bits a b:ℝ) := by
  have h := Integer.Sparse.upper_bound bits (2*a)
  simp only [Rat.cast_mul,Rat.cast_ofNat] at h
  simp only [allowance,bar,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,sq]
  exact add_le_add_right (mul_le_mul_of_nonneg_right h (Rat.cast_nonneg.mpr hb)) _

theorem totalBar_le (bits : ℕ) (hg : s.good) :
    s.ledger.target.width s.targetSlack s.targetCost ≤ (s.totalBar bits:ℝ) := by
  have h := allowance_le bits (sum4 s.targetHeat) _ hg.1
  rw [sum4_eq] at h
  rw [totalBar,Rat.cast_add]
  exact add_le_add_left h _

theorem spaceBar_le (bits : ℕ) (hg : s.good) :
    s.widths.space ≤ (s.spaceBar bits:ℝ) := by
  have h := allowance_le bits (sum4 s.chosenHeat) _ hg.2.1
  rw [sum4_eq] at h
  rw [spaceBar,Rat.cast_add]
  exact add_le_add_left h _

theorem solverBar_le (bits : ℕ) (hg : s.good) :
    s.widths.time ≤ (s.solverBar bits:ℝ) := by
  have h := allowance_le bits (sum4 s.midHeat) _ hg.2.2.1
  rw [sum4_eq] at h
  exact h

theorem bars_le (bits : ℕ) (hg : s.good) (i : Fin 8) :
    s.ledger.uncertainty s.targetSlack s.targetCost s.widths s.same i ≤ (s.bars bits i:ℝ) := by
  fin_cases i
  · exact le_rfl
  · exact allowance_le bits (s.targetHeat 0) _ hg.1
  · exact allowance_le bits (s.targetHeat 1) _ hg.1
  · exact allowance_le bits (s.targetHeat 2) _ hg.1
  · exact allowance_le bits (s.targetHeat 3) _ hg.1
  · change (if s.same then 0 else s.ledger.target.width s.targetSlack s.targetCost +
      s.widths.space) ≤ ((if s.same then 0 else s.totalBar bits + s.spaceBar bits : ℚ):ℝ)
    split
    · exact Rat.cast_zero.symm.le
    rw [Rat.cast_add]
    exact add_le_add (s.totalBar_le bits hg) (s.spaceBar_le bits hg)
  · change s.widths.space + s.widths.time ≤ ((s.spaceBar bits + s.solverBar bits:ℚ):ℝ)
    rw [Rat.cast_add]
    exact add_le_add (s.spaceBar_le bits hg) (s.solverBar_le bits hg)
  · exact s.solverBar_le bits hg

structure Certificate (x : Ledger) (bits : ℕ) : Prop where
  eight : ∀ i, |x.values i - (s.values i:ℝ)| ≤ (s.bars bits i:ℝ)
  total : |x.target.total - (s.total:ℝ)| ≤ (s.totalBar bits:ℝ)
  error : |x.target.total - (s.stopped:ℝ)| ≤ (s.netError bits:ℝ)
  sum : (∑ i, s.values i) = s.stopped
  closed : (∑ i, x.values i) = (s.stopped:ℝ)

theorem certify {x : Ledger} (bits : ℕ) (hg : s.good)
    (hl : Ledger.Valid x s.ledger s.targetSlack s.targetCost s.widths s.same) :
    s.Certificate x bits := by
  refine ⟨?_,?_,?_,s.signed,?_⟩
  · intro i
    rw [s.values_eq]
    exact le_trans (hl.eight i) (s.bars_le bits hg i)
  · rw [s.total_eq]
    exact le_trans hl.source.total (s.totalBar_le bits hg)
  · rw [netError,Rat.cast_add,Rat.cast_abs,Rat.cast_sub,s.total_eq]
    exact le_trans hl.stopped_error (add_le_add_left (s.totalBar_le bits hg) _)
  · rw [Ledger.sum,hl.stop]
    rfl

end Readout
end Kasumi.Grid

#print axioms Kasumi.Grid.Readout.check_iff
#print axioms Kasumi.Grid.Readout.signed
#print axioms Kasumi.Grid.Readout.sum4_eq
#print axioms Kasumi.Grid.Readout.total_eq
#print axioms Kasumi.Grid.Readout.values_eq
#print axioms Kasumi.Grid.Readout.allowance_le
#print axioms Kasumi.Grid.Readout.totalBar_le
#print axioms Kasumi.Grid.Readout.spaceBar_le
#print axioms Kasumi.Grid.Readout.solverBar_le
#print axioms Kasumi.Grid.Readout.bars_le
#print axioms Kasumi.Grid.Readout.certify
