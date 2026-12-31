import ImpactDiffuseFrontJump
import ImpactPopulationExperiment

/-!
The incidence mass and mixed coordinate are computed from the two one-sided traces. The
material tag is one on the entire graph.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Rail (tilt)
variable (D : Regime) (j : Bool) (x : X)

open Rail.Stability (encode)

def rates := Flow.physical 1 D.work D.heating 0 0 0

theorem split_rates :
    Calorimetry.split (body D false) (body D true) x ν D.speed 1 (ent D false (x 2)) (ent D true (x 2))
      (caloric D) = rates D := by
  simp only [Calorimetry.split,Interface.isentropic,Interface.heating,flow_rate,
    if_pos D.m_pos.le,specific,chart,exp_ent,one_mul,rates]
  norm_num [stretchX,temp,Regime.work,Regime.heating]
  rw [← D.scaled]
  congr 1 <;> ring

theorem encode_trace : encode 1 (Interface.volume (body D j) x,ent D j (x 2)) ∈ (occupied D) := by
  simpa [specific,encode,station] using trace_in D j (x 2)

theorem mixed_coordinate :
    Calorimetry.sample (body D false) (body D true) x ν D.speed 1 1 (ent D false (x 2)) (ent D true (x 2)) =
      ⟨D.m,hiddenState D (x 2)⟩ := by
  simp [Calorimetry.sample,Interface.Germ.mixed,flow_rate,D.m_pos.le,abs_of_pos D.m_pos,specific,stretchX,encode,hiddenState]

theorem measured : Calorimetry.Reading (occupied D) (stable D) (Curved.shock D.speed) x
    (body D false) (body D true) (rates D) ⟨D.m,hiddenState D (x 2)⟩ := by
  rw [← split_rates D x,← mixed_coordinate D x]
  exact .solid (Curved.shock_frame D.speed x) one_pos (encode_trace D false x)
    (encode_trace D true x) (shock D x)

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.split_rates
#print axioms Kasumi.Impact.Atlas.DiffuseFront.encode_trace
#print axioms Kasumi.Impact.Atlas.DiffuseFront.mixed_coordinate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.measured
