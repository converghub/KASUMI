import PressureWorkEncodedRun

/-! Integer-valued coefficients represented exactly in the real vector spaces used by the solver. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

def Whole (x : ℝ) := ∃ n : ℤ, x=n
def IntegralVec {I : Type*} (v : Vec I) := ∀ i, Whole (v i)

theorem whole_zero : Whole 0 := ⟨0,by simp⟩
theorem whole_one : Whole 1 := ⟨1,by simp⟩

theorem whole_add {a b : ℝ} (ha : Whole a) (hb : Whole b) : Whole (a+b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m+n,by simp⟩

theorem whole_sub {a b : ℝ} (ha : Whole a) (hb : Whole b) : Whole (a-b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m-n,by simp⟩

theorem whole_mul {a b : ℝ} (ha : Whole a) (hb : Whole b) : Whole (a*b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m*n,by simp⟩

variable {I : Type*} {v w : Vec I}

theorem whole_sum {f : I → ℝ} (s : Finset I) (h : ∀ i, Whole (f i)) :
    Whole (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact whole_zero
  | insert i s hi ih => rw [sum_insert hi]; exact whole_add (h _) ih

theorem lattice_add (hv : IntegralVec v) (hw : IntegralVec w) : IntegralVec (v+w) :=
  fun i => whole_add (hv i) (hw i)

theorem lattice_sub (hv : IntegralVec v) (hw : IntegralVec w) : IntegralVec (v-w) :=
  fun i => whole_sub (hv i) (hw i)

theorem lattice_smul {a : ℝ} (ha : Whole a) (hv : IntegralVec v) : IntegralVec (a • v) :=
  fun i => whole_mul ha (hv i)

theorem lattice_dot [Fintype I] (hv : IntegralVec v) (hw : IntegralVec w) : Whole (dot I v w) := by
  rw [dot_sum]
  exact whole_sum _ (fun i => whole_mul (hv i) (hw i))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.whole_zero
#print axioms Kasumi.PressureWork.whole_one
#print axioms Kasumi.PressureWork.whole_add
#print axioms Kasumi.PressureWork.whole_sub
#print axioms Kasumi.PressureWork.whole_mul
#print axioms Kasumi.PressureWork.whole_sum
#print axioms Kasumi.PressureWork.lattice_add
#print axioms Kasumi.PressureWork.lattice_sub
#print axioms Kasumi.PressureWork.lattice_smul
#print axioms Kasumi.PressureWork.lattice_dot
