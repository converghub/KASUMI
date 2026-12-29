import ImpactStableArc

/-! A local change of caloric law acts by opposite increments on the two surface sources. -/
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

variable {φ : Scalar}

variable (c : Rim.Arc)
open Control

def faceSum (h : Flow.Rates → ℝ) (J : Flow.Loads Bool) (e : Flow.Face Bool) :=
  ∑ i, h (J e i)

theorem curved_change (r : Rig) (q : ℝ) (h : Flow.Rates → ℝ) :
    faceSum h (curved r f c q) = fun e => faceSum h (Rim.loads r f c) e +
      delta (h (rate r q)-h (rate r (reference r))) e := by
  funext e
  by_cases he : solidWave e
  · simp only [faceSum,curved,replace,if_pos he,same_where_solid f c r e he,
      original f r e he,delta,reference,Fintype.sum_bool]
    ring
  simp [faceSum,curved,replace,he,delta]

theorem curved_shock (r : Rig) (q : ℝ) :
    Flow.front (curved r f c q) =
      fun e => Flow.front (Rim.loads r f c) e + delta (q-reference r) e := by
  have H := curved_change f c r q Flow.Rates.shock
  simpa only [rate,Flow.physical,one_mul] using H

theorem curved_work (r : Rig) (q : ℝ) :
    Flow.pressure (curved r f c q) =
      fun e => Flow.pressure (Rim.loads r f c) e + delta (reference r-q) e := by
  have H := curved_change f c r q Flow.Rates.work
  simpa only [rate,Flow.physical,one_mul,sub_sub_sub_cancel_left] using H

theorem curved_slip (r : Rig) (q : ℝ) :
    Flow.sliding (curved r f c q) = Flow.sliding (Rim.loads r f c) := by
  have H := curved_change f c r q Flow.Rates.slip
  simpa only [rate,Flow.physical,delta,sub_self,mul_zero,ite_self,add_zero] using H

theorem curved_measurable (r : Rig) (q : ℝ) :
    Flow.MeasurableHeat (Rim.mesh r f c) (curved r f c q) := by
  have h := Rim.measurable r f c
  refine ⟨h.compression,h.drag,h.fluid,h.solid,?_,?_,?_⟩
  · rw [curved_work]
    exact regular_add h.pressure (regular_delta _ _)
  · rw [curved_shock]
    exact regular_add h.front (regular_delta _ _)
  · rw [curved_slip]
    exact h.slip

theorem transverse_zero (r : Rig) (q : ℝ) (j : Bool) (φ : Scalar) :
    surface (Rim.stack r f c j) (delta q) φ = 0 := by
  have hn (t : ℝ) : (plane t).n ≠ 1 := by exact (by decide : (2 : Slot) ≠ 1)
  have hg : (Rim.graph c).n ≠ 1 := by exact (by decide : (2 : Slot) ≠ 1)
  simp only [Rim.stack,Rim.lower,top,surface_split,surface_leaf,area,Function.comp_apply,
    delta,solidWave,meet,hn,hg,false_and,if_false,zero_mul,integral_zero,add_zero]

theorem curved_delta (r : Rig) (q : ℝ) (φ : Scalar) :
    surface (Rim.mesh r f c) (delta q) φ = q * exposure r φ := by
  rw [←delta_eq f,Rim.mesh,mesh,surface_split,surface_split,zero_stack,zero_stack,
    transverse_zero,transverse_zero]
  rfl

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.curved_change
#print axioms Kasumi.Impact.Atlas.Rail.Stability.curved_shock
#print axioms Kasumi.Impact.Atlas.Rail.Stability.curved_work
#print axioms Kasumi.Impact.Atlas.Rail.Stability.curved_slip
#print axioms Kasumi.Impact.Atlas.Rail.Stability.curved_measurable
#print axioms Kasumi.Impact.Atlas.Rail.Stability.transverse_zero
#print axioms Kasumi.Impact.Atlas.Rail.Stability.curved_delta
