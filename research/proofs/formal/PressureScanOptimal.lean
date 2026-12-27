import PressureScanGuarantee

/-! A rational positive consistency check implies existence, six simultaneous estimates and accuracy within any prescribed excess above the smallest possible common radius. -/
namespace Kasumi.PressureScan
open Cut Finset
open Buried Buried.Hermite
open BuriedFV
open SlipShock (I)
variable (o : PressureScan.Data) (steps : List ℚ) (η : ℚ)
variable {a : Range} (h : Accepted o steps η a)
  (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  {A : Train a} (hf : FitsScan D b y α A o.n o.s o.ε (realRow o.raw))

include h hf
theorem excess (K : ℝ) (E : Components)
    (hK : ∀ B : Train a, FitsScan D b y α B o.n o.s o.ε (realRow o.raw) →
      Within K (exactTerms D α L hL b y B (qSteps (course o steps))) E) :
    ((answer o steps η).jointRadius:ℝ) < K+η := by
  have hp : (0:ℝ) < η := by exact_mod_cast h.positive
  have hn := ((abs_nonneg _).trans (hK _ hf).shock)
  have ht := allowed_time h.integrator.schedule
  rw [h.matchTime] at ht
  obtain ⟨l,u,hw⟩ := consistent o steps η h D b y α hf
  have he := (within_any D b y α h.sample.1 (count_exact o steps η h) L hL ht h.length hw hp).2
    E.shock K (fun B hB => by rw [←h.matchTime]; exact (hK B hB).shock)
  have hv : ((answer o steps η).decomposition.solverRadius : ℝ) < (η:ℝ)/2 := by
    exact_mod_cast h.integrator.tolerance.2
  change ↑(max (rad (certify o η)) (answer o steps η).decomposition.solverRadius) < K+↑η
  rw [Rat.cast_max,max_lt_iff,←radius_cast,certify_cast o h.model]
  exact ⟨he,by linarith only [hp,hn,hv]⟩

omit h hf in
theorem real_confirmed {r : Report} (hr : run o steps η = some r) (hc : r.confirmed=true) :
    ∃ a : Range, On o a ∧
     (∃ S : Train a, FitsScan D b y α S o.n o.s o.ε (realRow o.raw)) ∧
     (∀ B : Train a, FitsScan D b y α B o.n o.s o.ε (realRow o.raw) →
       Calculation D α L hL b B (qSteps (course o steps)) ∧
       Enclosure (exactTerms D α L hL b y B (qSteps (course o steps))) (asTerms r.decomposition.terms)
          1 0 r.shockRadius 0 r.decomposition.solverRadius ∧
       Within r.jointRadius (exactTerms D α L hL b y B (qSteps (course o steps))) (asTerms r.decomposition.terms)) ∧
     (∀ K E, (∀ B : Train a, FitsScan D b y α B o.n o.s o.ε (realRow o.raw) →
       Within K (exactTerms D α L hL b y B (qSteps (course o steps))) E) →
       (r.jointRadius:ℝ) < K+η) := by
  obtain ⟨rfl,a,ha⟩ := succeed o steps η hr
  obtain ⟨B,hB,_⟩ := witness o steps η ha hc D b y α
  refine ⟨a,ha.model,⟨B,hB⟩,?_,excess o steps η ha D b y α L hL hB⟩
  intro S hS
  have hl : 0 < S.points.length := hS.1.symm ▸ (Nat.lt_of_lt_of_le (by decide : 0<2) ha.length)
  exact ⟨BuriedFV.complete D α L hL b S hl ha.integrator.schedule,
    estimates o steps η ha D b y α L hL hS,uniform o steps η ha D b y α L hL hS⟩

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.excess
#print axioms Kasumi.PressureScan.real_confirmed
