import ImpactEnvelopeLocal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Coordinates for the specific volume and specific entropy. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def pair (τ s : ℝ) : Plane := !₂[τ, s]
def cone : Set (Dual Plane) := {g | g (pair 1 0) < 0 ∧ 0 < g (pair 0 1)}
def positive : Set Plane := {x | 0 < x 0}

theorem fst (τ s : ℝ) : pair τ s 0 = τ := rfl
theorem snd (τ s : ℝ) : pair τ s 1 = s := rfl
theorem pair_eta (p : Plane) : pair (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.fst
#print axioms Kasumi.Impact.Envelope.snd
#print axioms Kasumi.Impact.Envelope.pair_eta
