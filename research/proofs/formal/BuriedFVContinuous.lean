import BuriedFVCompetitor
import BuriedFVExact

/-! The analytic trajectory is the unique conservative row solution at every finite time and has the full drag-plus-conduction entropy production. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

theorem candidate_exact (w : Box a z d) (ht : 0 ≤ t) :
    Candidate a D B α z d L hL (fun r => solution a D α z d r B) t := by
  refine ⟨ht,w,?_,fun r hr => ?_⟩
  · rw [exact_zero]
    rfl
  exact local_evolution D B L hL (exact_evolution D α L hL w hr.1)

theorem continuous_unique {Q : ℝ → Row} (w : Box a z d) (ht : 0 ≤ t)
    (hq : Q 0=row a D α z d) (he : ∀ r ∈ Icc 0 t, Evolution D L hL Q r) :
    Q t=solution a D α z d t := by
  funext B
  have hc : Candidate a D B α z d L hL (fun r => Q r B) t := by
    refine ⟨ht,w,?_,fun r hr => local_evolution D B L hL (he r hr)⟩
    rw [hq]
    rfl
  have hr := candidate_unique hc (candidate_exact D B α L hL w ht)
  exact hr

include L hL in
theorem entropy_rate (w : Box a z d) (ht : 0 ≤ t) :
    let q := fun r => solution a D α z d r B
    HasDerivAt (fun r => PhaseODE.entropy (weight a) (temperatureOf (q r)))
      (PhaseODE.friction (EulerRay.vel (q t)) (temperatureOf (q t)) (link (q t))+
       PhaseODE.conduction mix (temperatureOf (q t))) t :=
  by
    have he := PhaseODE.entropy_deriv (flow_relaxation (candidate_exact D B α L hL w ht))
    exact he

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.candidate_exact
#print axioms Kasumi.BuriedFV.continuous_unique
#print axioms Kasumi.BuriedFV.entropy_rate
