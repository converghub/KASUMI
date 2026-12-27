import PressureScanSearch

/-! A total executable solver from a rational scan and time grid. Consistency is decided exactly, including isolated algebraic fibers. All compatible physical trains satisfy the same near-minimax six-channel guarantee. -/
namespace Kasumi.PressureScan
open Cut Finset
open Buried Buried.Hermite
open BuriedFV
open SlipShock (I)
variable (o : PressureScan.Data) (steps : List ℚ) (η : ℚ)
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def assess := (run o steps η).map (fun r => (locate o r,r))

variable {r : Report} {f : Fiber.Finding}

theorem heard (hr : assess o steps η=some (f,r)) :
    r=answer o steps η ∧ f=locate o r ∧ ∃ a, Accepted o steps η a := by
  rw [assess] at hr
  cases hu : run o steps η with
  | none => rw [hu] at hr; contradiction
  | some v =>
    rw [hu] at hr
    change some (locate o v,v)=some (f,r) at hr
    rw [Option.some.injEq,Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact ⟨(succeed o steps η hu).1,rfl,(succeed o steps η hu).2⟩

theorem decision_exact (hr : assess o steps η=some (f,r)) :
    ∃ a : Range, On o a ∧
     (f.yes=true ↔ ∃ S : Train a, FitsScan D b y α S o.n o.s o.ε (realRow o.raw)) := by
  obtain ⟨_,rfl,a,h⟩ := heard o steps η hr
  exact ⟨a,h.model,locate_iff o h.model (by have := h.length; omega)
    (by exact_mod_cast h.sample.1) D b y α h.zero r⟩

theorem total (hr : assess o steps η=some (f,r)) (hc : f.yes=true) :
    ∃ a : Range, On o a ∧
     (∃ S : Train a, FitsScan D b y α S o.n o.s o.ε (realRow o.raw) ∧
       product S ∈ Fiber.interval f.window) ∧
     (∀ B : Train a, FitsScan D b y α B o.n o.s o.ε (realRow o.raw) →
       Calculation D α L hL b B (qSteps (course o steps)) ∧
       Enclosure (exactTerms D α L hL b y B (qSteps (course o steps))) (asTerms r.decomposition.terms)
          1 0 r.shockRadius 0 r.decomposition.solverRadius ∧
       Within r.jointRadius (exactTerms D α L hL b y B (qSteps (course o steps))) (asTerms r.decomposition.terms)) ∧
     (∀ K E, (∀ B : Train a, FitsScan D b y α B o.n o.s o.ε (realRow o.raw) →
       Within K (exactTerms D α L hL b y B (qSteps (course o steps))) E) →
       (r.jointRadius:ℝ) < K+η) := by
  obtain ⟨rfl,rfl,a,ha⟩ := heard o steps η hr
  obtain ⟨B,hB,hcB⟩ := locate_inside o ha.model (by have := ha.length; omega)
    (by exact_mod_cast ha.sample.1) D b y α ha.zero _ hc
  refine ⟨a,ha.model,⟨B,hB,hcB⟩,?_,excess o steps η ha D b y α L hL hB⟩
  intro S hS
  have hl : 0 < S.points.length := hS.1.symm ▸ (Nat.lt_of_lt_of_le (by decide : 0<2) ha.length)
  exact ⟨BuriedFV.complete D α L hL b S hl ha.integrator.schedule,
    estimates o steps η ha D b y α L hL hS,uniform o steps η ha D b y α L hL hS⟩

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.heard
#print axioms Kasumi.PressureScan.decision_exact
#print axioms Kasumi.PressureScan.total
