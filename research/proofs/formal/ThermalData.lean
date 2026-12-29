import PhaseODE

/-! Finite spectra, linear readings with independent absolute errors, and
the dual certificate. A mode of unit initial kinetic energy loses the
fraction `response l t` by time t. -/
noncomputable section
namespace Kasumi.Thermal
open Finset PhaseAffine

variable {I D : Type*} [Fintype I] [Fintype D]

def Prob (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def response (l t : ℝ) := 1 - Real.exp (-2*l*t)

def signal (L p : I → ℝ) (t : ℝ) := dot p (fun i => response (L i) t)

def see (A : D → I → ℝ) (p : I → ℝ) (j : D) := dot p (A j)

def Fit (A : D → I → ℝ) (ε y : D → ℝ) (p : I → ℝ) :=
  Prob p ∧ ∀ j, |y j - see A p j| ≤ ε j

def PairBound (A : D → I → ℝ) (ε : D → ℝ) (f : I → ℝ) (r : ℝ) :=
  ∀ p q, Prob p → Prob q → (∀ j, |see A p j - see A q j| ≤ 2*ε j) →
    |dot p f - dot q f| ≤ 2*r

def Dual (A : D → I → ℝ) (ε : D → ℝ) (f : I → ℝ) (r : ℝ) :=
  ∃ (a : ℝ) (b : D → ℝ), ∀ i,
    |f i - (a + ∑ j, b j * A j i)| + (∑ j, |b j| * ε j) ≤ r

theorem single {p : I → ℝ} (hp : Prob p) (i : I) : p i ≤ 1 :=
  (single_le_sum (f:=p) (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2

theorem response_zero (l : ℝ) : response l 0 = 0 := by simp [response]

end Kasumi.Thermal
#print axioms Kasumi.Thermal.single
#print axioms Kasumi.Thermal.response_zero
