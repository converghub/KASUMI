import ConditionFinding

/-! The rational six-output enclosure is certified against every compatible train. Its common radius is within the supplied excess of every other valid radius. -/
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
theorem solver_bound (ha : Measured D g y₀ α o P A) :
    Enclosure (exactTerms D α L hL g y₀ A (qSteps (course o grid)))
      (asTerms (make o P grid η).solution.terms)
      1 0 (make o P grid η).heatRadius 0 (make o P grid η).solution.solverRadius := by
  obtain ⟨l,u,he⟩ := has_ends D g y₀ α h.base h.sensors ha
  have hs := shock_error D g y₀ α L hL h.base he h.sensors (time_range h) (roundsQ o η) ha
  rw [←h.time] at hs
  have hg : |gross A (qSteps (course o grid)).sum-(grossQ o:ℝ)| ≤ 0 := by
    rw [energy h D g y₀ α ha,sub_self,abs_zero]
  have hh := direct_bound D α L hL g y₀ A (make o P grid η).solution.order
    h.integrator.schedule hs hg
  rw [ha.1.1] at hh
  rw [h.integrator.estimate,h.integrator.width]
  exact hh

theorem upper (ha : Measured D g y₀ α o P A) :
    Within (make o P grid η).joint (exactTerms D α L hL g y₀ A (qSteps (course o grid)))
      (asTerms (make o P grid η).solution.terms) := by
  have h₀ : (make o P grid η).joint =
    max (make o P grid η).heatRadius (make o P grid η).solution.solverRadius := rfl
  rw [h₀,Rat.cast_max]
  exact upper_max (solver_bound h D g y₀ α L hL ha)

theorem any (ha : Measured D g y₀ α o P A) (K : ℝ) (O : Components)
    (hb : Reliable (a:=a) D g y₀ α L hL o P (qSteps (course o grid)) K O) :
    ((make o P grid η).joint:ℝ)<K+η := by
  obtain ⟨l,u,he⟩ := has_ends D g y₀ α h.base h.sensors ha
  have hn := (abs_nonneg _).trans (hb _ ha).shock
  have hr := (optimal D g y₀ α L hL h.base he h.integrator.schedule K).mp ⟨O,hb⟩
  rw [h.time] at hr
  have hc := near h.base he h.sensors (time_range h) h.positive
  have hh : ((make o P grid η).solution.solverRadius:ℝ)<(η:ℝ)/2 := by
    exact_mod_cast h.integrator.tolerance.2
  have hp : (0:ℝ)<η := by exact_mod_cast h.positive
  change ↑(max (rad (output o P (roundsQ o η))) (make o P grid η).solution.solverRadius)<K+η
  rw [Rat.cast_max,max_lt_iff]
  exact ⟨lt_of_lt_of_le hc (add_le_add hr le_rfl), by linarith only [hh,hp,hn]⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.solver_bound
#print axioms Kasumi.Condition.upper
#print axioms Kasumi.Condition.any
