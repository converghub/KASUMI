import ConditionProgram

/-! The yes branch proves existence of a physical solution and the no branch proves inconsistency. Every compatible product lies inside the reported product bounds. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable (h : Enabled o P grid η a)

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

include h
theorem time_range : (o.t:ℝ)∈Set.Icc 0 (window a) := by
  rw [←h.time]
  exact allowed_time h.integrator.schedule

theorem consistency :
    (make o P grid η).finding.yes=true ↔ ∃ A : Train a, Measured D g y₀ α o P A := by
  rw [←possible_iff D g y₀ α h.base P]
  exact verdict (oriented h.base h.sensors) _ _ _

theorem contains (hy : (make o P grid η).finding.yes=true) :
    ∃ A : Train a, Measured D g y₀ α o P A ∧
      Buried.product A∈Fiber.interval (make o P grid η).finding.window := by
  obtain ⟨x,hx,hh⟩ := place (I:=limitsQ o) (oriented h.base h.sensors) (roundsQ o η)
    (guesses o (Cut.mid (productBox o P (roundsQ o η)))) hy
  obtain ⟨B,hb,rfl⟩ := (legal_iff D g y₀ α h.base P x).mp hh
  exact ⟨B,hb,hx⟩

theorem covers (ha : Measured D g y₀ α o P A) :
    Buried.product A∈Fiber.interval (make o P grid η).products :=
  product_cover h.base h.sensors (roundsQ o η) (enters_table D g y₀ α h.base ha)

theorem energy (ha : Measured D g y₀ α o P A) :
    gross A (qSteps (course o grid)).sum=(grossQ o:ℝ) := by
  rw [gross_value D g y₀ α h.base.length h.base.sample ha.1,h.time]
  simp [grossQ,caloric,read_exact o h.base.model]

theorem closes :
    closeSum (asTerms (make o P grid η).solution.terms) =
      o.n*changeU a Method.predictor (qSteps (course o grid)) :=
  h.integrator.closure

end Kasumi.Condition
#print axioms Kasumi.Condition.time_range
#print axioms Kasumi.Condition.consistency
#print axioms Kasumi.Condition.contains
#print axioms Kasumi.Condition.covers
#print axioms Kasumi.Condition.energy
#print axioms Kasumi.Condition.closes
