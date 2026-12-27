import CaseForceSign

/-! Computation by definitional reduction in the kernel. -/
namespace Kasumi.CaseForce
open Kasumi.PressureWork Kasumi.WallLedger

def total {n : ℕ} (f : Fin n → ℤ) : ℤ := ((List.finRange n).map f).sum
def every {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).all f

theorem total_eq {n : ℕ} (f : Fin n → ℤ) : total f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Fin.sum_univ_succ,←ih]
    simp [total,List.finRange_succ,Function.comp_def]

theorem every_eq {n : ℕ} (f : Fin n → Bool) :
    every f=true ↔ ∀ i, f i=true := by simp [every,List.all_eq_true]

variable {n m : ℕ} (c : Input (Fin n) (Fin m))

def netAt (x : Fin m → ℤ) (i : Fin n) : ℤ :=
  total fun e => (if c.inc.dst e=i then x e else 0) - (if c.inc.src e=i then x e else 0)

theorem netAt_eq (x : Fin m → ℤ) (i : Fin n) : netAt c x i = netZ c.inc x i := by
  rw [netAt,total_eq,netZ]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  split_ifs <;> ring

def testWeights := every fun e => decide (1 ≤ c.w e)
def testFlow := every fun i => decide (netAt c c.h i = netAt c (pred c) i - c.b i)
def testLoad := every fun i => decide (netAt c c.m i = netAt c (loadL c) i)

def testSign :=
  let a := total (fun e => c.l e*(c.v e - pred c e)) + total (fun e => difference c c.z e*c.h e)
  let b := a + total (fun e => c.l e*writeDiff c e)
  let r := total (fun e => c.h e*c.h e) * total (fun e => c.m e*c.m e)
  decide (0 < a ∧ b < 0 ∧ r < a^2 ∧ r < b^2)

theorem accept_weights (h : testWeights c = true) : valid c := by
  simpa only [testWeights,every_eq,decide_eq_true_eq,valid] using h

theorem accept_flows (h : testFlow c = true) (k : testLoad c = true) : checks c := by
  simp only [testFlow,testLoad,every_eq,decide_eq_true_eq,netAt_eq] at h k
  exact ⟨h,k⟩

theorem accept_sign (h : testSign c = true) : crossing c := by
  simpa only [testSign,total_eq,decide_eq_true_eq,crossing,centerZ,installed,radiusZ,gram,
    Pi.sub_apply] using h

end Kasumi.CaseForce
#print axioms Kasumi.CaseForce.total_eq
#print axioms Kasumi.CaseForce.every_eq
#print axioms Kasumi.CaseForce.netAt_eq
#print axioms Kasumi.CaseForce.accept_weights
#print axioms Kasumi.CaseForce.accept_flows
#print axioms Kasumi.CaseForce.accept_sign
