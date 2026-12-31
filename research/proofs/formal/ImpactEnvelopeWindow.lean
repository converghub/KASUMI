import ImpactEnvelopeReading
import ImpactEnvelopeTight

/-! Observation windows when the full Hessian has a known upper bound. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {t u P T : ℝ}


def BoundedLaw (t : ℝ) (F : Plane → ℝ) := ∀ x, TightAt t cone F x

def Window (t : ℝ) (p : Plane) (f : Plane → ℝ) (S : Set Plane) : Set ℝ :=
  {u | ∃ F, BoundedLaw t F ∧ Fits f F S ∧ F p = u}

def penalty (t P T a b : ℝ) := t/2*((P-a)^2+(T-b)^2)

def Allows (t : ℝ) (p : Plane) (u P T : ℝ) (f : Plane → ℝ) (x : Plane) :=
  f x - pval f x * (p 0-x 0) + tval f x * (p 1-x 1) +
    penalty t P T (pval f x) (tval f x) < u ∧
  u - P*(x 0-p 0) + T*(x 1-p 1) + penalty t P T (pval f x) (tval f x) < f x

def FitsTable {ι : Type*} (t : ℝ) (A : ι → Reading) :=
  (∀ i, 0 < (A i).τ ∧ 0 < (A i).P ∧ 0 < (A i).T) ∧
  ∀ i j, i ≠ j → supportPlane (A i) (A j).τ (A j).s +
    penalty t (A j).P (A j).T (A i).P (A i).T < (A j).U

theorem reads_pressure {ι : Type*} {A : ι → Reading} (h : Reads A F) (i : ι) :
    pval F (site (A i)) = (A i).P ∧ tval F (site (A i)) = (A i).T := by
  simp [pval,tval,(h i).2,gradient,slope_apply,fst,snd]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.reads_pressure
