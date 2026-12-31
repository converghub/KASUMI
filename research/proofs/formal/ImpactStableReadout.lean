import ImpactStableSystem

/-! The invisible direction in the thermomechanical accounting of a solid shock. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

def delta (q : ℝ) (e : Flow.Face Bool) := if solidWave e then 2*q else 0
def reference (r : Rig) := r.o.loss (r.material true).g.γ

theorem shock_diff (r : Rig) (q : ℝ) :
    Flow.front (loads r f q) = fun e => Flow.front (Rail.loads r f) e +
      delta (q-reference r) e := by
  funext e
  by_cases h : solidWave e
  · simp only [Flow.front,loads,replace,if_pos h,original f r e h,delta,
      reference,Fintype.sum_bool,rate,Flow.physical]
    ring
  simp [Flow.front,loads,replace,h,delta]

theorem work_diff (r : Rig) (q : ℝ) :
    Flow.pressure (loads r f q) = fun e => Flow.pressure (Rail.loads r f) e +
      delta (reference r-q) e := by
  funext e
  by_cases h : solidWave e
  · simp only [Flow.pressure,loads,replace,if_pos h,original f r e h,delta,
      reference,Fintype.sum_bool,rate,Flow.physical]
    ring
  simp [Flow.pressure,loads,replace,h,delta]

theorem slip_eq (r : Rig) (q : ℝ) :
    Flow.sliding (loads r f q) = Flow.sliding (Rail.loads r f) := by
  funext e
  by_cases h : solidWave e
  · simp only [Flow.sliding,loads,replace,if_pos h,original f r e h,rate,Flow.physical]
  simp only [Flow.sliding,loads,replace,if_neg h]

theorem normal_regular (g : Graph) (q : ℝ) (l t : Flow.Mesh Bool) :
    Nice (delta q ∘ meet g l t) := by
  by_cases h : g.n = 1
  · have hm : MeasurableSet {z : Vec | 1 < face g z 2} := (isOpen_lt continuous_const
      ((continuous_apply _).comp (face_cont g))).measurableSet
    simp only [Function.comp_def,delta,solidWave,meet,point,h,true_and]
    exact Nice.choose hm (nice continuous_const) (nice continuous_const)
  simp only [Function.comp_def,delta,solidWave,meet,h,false_and,if_false]
  exact nice continuous_const

theorem regular_delta (q : ℝ) (m : Flow.Mesh Bool) :
    RegularFaces (delta q) m := by
  induction m with
  | leaf => trivial
  | split g l t hl ht => exact ⟨hl,ht,normal_regular g q l t⟩

theorem measurable (r : Rig) (q : ℝ) :
    Flow.MeasurableHeat (mesh r f) (loads r f q) := by
  have h := Rail.measurable r f
  refine ⟨h.compression,h.drag,h.fluid,h.solid,?_,?_,?_⟩
  · rw [work_diff]
    exact regular_add h.pressure (regular_delta _ _)
  · rw [shock_diff]
    exact regular_add h.front (regular_delta _ _)
  · rw [slip_eq]
    exact h.slip

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.shock_diff
#print axioms Kasumi.Impact.Atlas.Rail.Stability.work_diff
#print axioms Kasumi.Impact.Atlas.Rail.Stability.slip_eq
#print axioms Kasumi.Impact.Atlas.Rail.Stability.normal_regular
#print axioms Kasumi.Impact.Atlas.Rail.Stability.regular_delta
#print axioms Kasumi.Impact.Atlas.Rail.Stability.measurable
