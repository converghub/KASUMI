import BuriedFVRatHeat

/-! A checked end-to-end rational path. Tolerance controls the solver contribution only. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord


structure QReport where
  order : ℕ
  perTile : QHeat
  terms : QTerms
  solverRadius : ℚ
  deriving Repr

def report (q : QInput) (n : ℕ) (S G : ℚ) : QReport :=
  let z := qHeat q n
  ⟨n,z,qTerms q z S G,qUncertainty q z⟩

def solveQ (q : QInput) (η S G : ℚ) : Option QReport :=
  if validInput q = true ∧ 0 < η then some (report q (qDepth q η) S G) else none

variable {q : QInput} {η S G : ℚ} {out : QReport}
theorem solveQ_iff :
    solveQ q η S G = some out ↔
      validInput q = true ∧ 0 < η ∧ out=report q (qDepth q η) S G := by
  unfold solveQ
  split
  · rename_i h
    exact ⟨fun he => ⟨h.1,h.2,(Option.some.inj he).symm⟩,
      fun he => congrArg some he.2.2.symm⟩
  rename_i h
  exact ⟨fun he => by contradiction, fun he => False.elim (h ⟨he.1,he.2.1⟩)⟩

structure Certified (q : QInput) (a : Range) (η S G : ℚ) (out : QReport) : Prop where
  count : 0 < q.count
  schedule : Schedule a (qSteps q)
  result : Matches a (qSteps q) out.order out.perTile
  interval : changeExact a (qSteps q).sum ∈
    Icc (out.perTile.lower:ℝ) (out.perTile.upper:ℝ)
  tolerance : 0 ≤ out.solverRadius ∧ out.solverRadius < η/2
  estimate : asTerms out.terms = direct out.order a q.count (qSteps q) S G
  width : (out.solverRadius:ℝ) = q.count*spreadE out.order a (qSteps q)
  closure : closeSum (asTerms out.terms) = q.count*changeU a Method.predictor (qSteps q)

theorem report_verified (hv : validInput q = true) (hη : 0 < η) :
    Certified q (asRange q hv) η S G (report q (qDepth q η) S G) := by
  have hw := qSchedule q hv
  have hm := qHeat_cast q hv (qDepth q η)
  have he := qTerms_cast q hv (qDepth q η) S G
  have hr := qUncertainty_cast q hv (qDepth q η)
  refine ⟨qCount q hv,hw,hm,?_,?_,he,hr,?_⟩
  · simp only [report,hm.lower,hm.upper]
    exact bracket _ hw
  · have hp : (0:ℝ) < η := by exact_mod_cast hη
    have h1 : 0 ≤ (qUncertainty q (qHeat q (qDepth q η)):ℝ) := by
      rw [hr]
      exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (center_bound hw _))
    have h2 : (qUncertainty q (qHeat q (qDepth q η)):ℝ) < η/2 := by
      rw [hr,qDepth_cast q hv]
      exact train_precision hw q.count hp
    simp only [report]
    exact_mod_cast And.intro h1 h2
  simp only [report,he,direct_closure]

theorem solveQ_verified (h : solveQ q η S G = some out) :
    ∃ hv : validInput q = true, Certified q (asRange q hv) η S G out := by
  obtain ⟨hv,hη,rfl⟩ := solveQ_iff.mp h
  exact ⟨hv,report_verified hv hη⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.solveQ_iff
#print axioms Kasumi.BuriedFV.report_verified
#print axioms Kasumi.BuriedFV.solveQ_verified
