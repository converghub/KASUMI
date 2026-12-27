import ConditionCertify

/-! Conditional reference-free estimation over the entire physical fiber. A rejected dataset cannot be used to certify a heat budget. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {f : Device}
variable {grid : List ℚ} {η : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {r : Summary}

structure Guarantee (o : PressureScan.Data) (grid : List ℚ) (η : ℚ) (r : Summary)
    (M : Train a → Prop) : Prop where
  range : On o a
  schedule : Schedule a (qSteps (course o grid))
  time : (qSteps (course o grid)).sum=(o.t:ℝ)
  consistent : r.finding.yes=true ↔ ∃ A, M A
  witness : r.finding.yes=true → ∃ A, M A ∧ Buried.product A∈Fiber.interval r.finding.window
  closure : closeSum (asTerms r.solution.terms) =
      o.n*changeU a Method.predictor (qSteps (course o grid))
  bound : ∀ A, M A →
    Buried.product A∈Fiber.interval r.products ∧ Calculation D α L hL g A (qSteps (course o grid)) ∧
    Enclosure (exactTerms D α L hL g y₀ A (qSteps (course o grid))) (asTerms r.solution.terms)
      1 0 r.heatRadius 0 r.solution.solverRadius ∧
    Within r.joint (exactTerms D α L hL g y₀ A (qSteps (course o grid))) (asTerms r.solution.terms)
  excess : r.finding.yes=true → ∀ K E, (∀ A, M A →
    Within K (exactTerms D α L hL g y₀ A (qSteps (course o grid))) E) → (r.joint:ℝ)<K+η

theorem guarantee (h : Enabled o P grid η a) :
    Guarantee D g y₀ α L hL o grid η (make o P grid η) (Measured (a:=a) D g y₀ α o P) := by
  refine ⟨h.base.model,h.integrator.schedule,h.time,consistency h D g y₀ α,contains h D g y₀ α,
    closes h,?_,?_⟩
  · intro A hA
    have h₀ := h.base.length
    have hn : 0<A.points.length := by rw [hA.1.1];omega
    exact ⟨covers h D g y₀ α hA,BuriedFV.complete D α L hL g A hn h.integrator.schedule,
      solver_bound h D g y₀ α L hL hA,upper h D g y₀ α L hL hA⟩
  intro hy
  obtain ⟨A,hA⟩ := (consistency h D g y₀ α).mp hy
  exact any h D g y₀ α L hL hA

theorem total (hr : compute o P grid η=some r) :
    ∃ a, Basis o a ∧ Okay a P ∧
      Guarantee D g y₀ α L hL o grid η r (Measured (a:=a) D g y₀ α o P) := by
  obtain ⟨rfl,a,h⟩ := built hr
  exact ⟨a,h.base,h.sensors,guarantee D g y₀ α L hL h⟩

theorem prefix_total (hr : compute (plain o) P grid η=some r) :
    ∃ a, Basis o a ∧ Okay a P ∧
      Guarantee D g y₀ α L hL o grid η r (MeasuredPrefix (a:=a) D g y₀ α o P) := by
  obtain ⟨a,h,hp,hh⟩ := total D g y₀ α L hL hr
  have hv : Basis o a := ⟨⟨h.model.1,h.model.2⟩,h.length,h.sample,h.count⟩
  have hm : Measured (a:=a) D g y₀ α (plain o) P=MeasuredPrefix D g y₀ α o P :=
    funext fun _ => propext (unrestricted D g y₀ α hv)
  rw [hm] at hh
  exact ⟨a,hv,hp,⟨hh.range,hh.schedule,hh.time,hh.consistent,hh.witness,hh.closure,hh.bound,hh.excess⟩⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.guarantee
#print axioms Kasumi.Condition.total
#print axioms Kasumi.Condition.prefix_total
