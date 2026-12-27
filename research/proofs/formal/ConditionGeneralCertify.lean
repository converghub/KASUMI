import ConditionGeneralProgram

/-! The same finite-volume error certificates and exact balance apply to every member of a nonconvex admissible set. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (h : BroadReady o S grid η a)
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

include h
theorem broad_time : (o.t:ℝ)∈Set.Icc 0 (window a) := by
  rw [←h.time]
  exact allowed_time h.integrator.schedule


theorem broad_solver_bound (ha : Conforms D g y₀ α o S A) :
    Enclosure (exactTerms D α L hL g y₀ A (qSteps (course o grid)))
      (asTerms (broadResult o S grid η).solution.terms)
      1 0 (broadResult o S grid η).heatRadius 0 (broadResult o S grid η).solution.solverRadius := by
  obtain ⟨l,u,he⟩ := envelope h.feasible
  have hs := broad_shock_error D g y₀ α L hL h.base he (broad_time h) (roundsQ o η) ha
  rw [←h.time] at hs
  have hg : |gross A (qSteps (course o grid)).sum-(grossQ o:ℝ)| ≤ 0 := by
    rw [gross_value D g y₀ α h.base.length h.base.sample ha.1,h.time,
      show caloric a o.n o.s o.t (realRow o.raw)=(grossQ o:ℝ) by
        simp [grossQ,caloric,read_exact o h.base.model],sub_self,abs_zero]
  have hh := direct_bound D α L hL g y₀ A (broadResult o S grid η).solution.order
    h.integrator.schedule hs hg
  rw [ha.1.1] at hh
  rw [h.integrator.estimate,h.integrator.width]
  exact hh

theorem broad_upper (ha : Conforms D g y₀ α o S A) :
    Within (broadResult o S grid η).joint (exactTerms D α L hL g y₀ A (qSteps (course o grid)))
      (asTerms (broadResult o S grid η).solution.terms) := by
  have h₀ : (broadResult o S grid η).joint =
    max (broadResult o S grid η).heatRadius (broadResult o S grid η).solution.solverRadius := rfl
  rw [h₀,Rat.cast_max]
  exact upper_max (broad_solver_bound h D g y₀ α L hL ha)

theorem broad_any (ha : Conforms D g y₀ α o S A) (K : ℝ) (O : Components)
    (hb : ∀ A : Train a, Conforms D g y₀ α o S A →
      Within K (exactTerms D α L hL g y₀ A (qSteps (course o grid))) O) :
    ((broadResult o S grid η).joint:ℝ)<K+η := by
  obtain ⟨l,u,he⟩ := envelope h.feasible
  have hn := (abs_nonneg _).trans (hb _ ha).shock
  have hr := (nonlinear_optimal D g y₀ α L hL h.base he h.integrator.schedule K).mp ⟨O,hb⟩
  rw [h.time] at hr
  have hc := broad_near h.base he (broad_time h) h.positive
  have hh : ((broadResult o S grid η).solution.solverRadius:ℝ)<(η:ℝ)/2 := by
    exact_mod_cast h.integrator.tolerance.2
  have hp : (0:ℝ)<η := by exact_mod_cast h.positive
  change ↑(max (rad (signal o S (roundsQ o η))) (broadResult o S grid η).solution.solverRadius)<K+η
  rw [Rat.cast_max,max_lt_iff]
  exact ⟨lt_of_lt_of_le hc (add_le_add hr le_rfl), by linarith only [hh,hp,hn]⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.broad_time
#print axioms Kasumi.Condition.broad_solver_bound
#print axioms Kasumi.Condition.broad_upper
#print axioms Kasumi.Condition.broad_any
