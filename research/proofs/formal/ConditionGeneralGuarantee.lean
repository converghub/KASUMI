import ConditionGeneralCertify

/-! Existence of at least one actual realization inside the reported lower bracket, sharp error excess, and simultaneous validity on every compatible train. -/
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
theorem broad_witness :
    ∃ A : Train a, Conforms D g y₀ α o S A ∧
      Buried.product A∈Fiber.interval (broadResult o S grid η).finding.window := by
  obtain ⟨l,u,he⟩ := envelope h.feasible
  obtain ⟨A,hA,rfl⟩ := (conforms_iff D g y₀ α h.base S _).mp he.lower.legal
  exact ⟨A,hA,(reaches he.lower (roundsQ o η)).legal.1⟩

theorem broad_guarantee :
    Guarantee D g y₀ α L hL o grid η (broadResult o S grid η) (Conforms (a:=a) D g y₀ α o S) := by
  have hw := broad_witness h D g y₀ α
  have hv := (broad_iff D g y₀ α h.base S).mp h.feasible
  refine ⟨h.base.model,h.integrator.schedule,h.time,iff_of_true rfl hv,fun _ => hw,
    h.integrator.closure,?_,?_⟩
  · intro A hA
    have h₀ := h.base.length
    have hn : 0<A.points.length := by rw [hA.1.1];omega
    exact ⟨pair_covers D g y₀ α h.base (roundsQ o η) hA,
      BuriedFV.complete D α L hL g A hn h.integrator.schedule,
      broad_solver_bound h D g y₀ α L hL hA,broad_upper h D g y₀ α L hL hA⟩
  intro _
  obtain ⟨A,hA⟩ := hv
  exact broad_any h D g y₀ α L hL hA

omit h in
theorem broad_total (hr : broadSolve o S grid η=some (some r)) :
    ∃ a, Basis o a ∧ r.finding.yes=true ∧
      Guarantee D g y₀ α L hL o grid η r (Conforms (a:=a) D g y₀ α o S) := by
  obtain ⟨rfl,a,ha⟩ := broad_built hr
  exact ⟨a,ha.base,rfl,broad_guarantee ha D g y₀ α L hL⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.broad_witness
#print axioms Kasumi.Condition.broad_guarantee
#print axioms Kasumi.Condition.broad_total
