import ImpactStableReadout

/-! The weight of the solid front is strictly positive for every observation of the sliding junction. -/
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
def exposure (r : Rig) (φ : Scalar) :=
  area (shock r.D) (fun y => if 1 < face (shock r.D) y 2 then 2 else 0) φ

theorem zero_stack (r : Rig) (q : ℝ) (j : Bool) (φ : Scalar) :
    surface (stack r f j) (delta q) φ = 0 := by
  have hn (t : ℝ) : (plane t).n ≠ 1 := by exact (by decide : (2 : Slot) ≠ 1)
  simp only [stack,top,surface_split,surface_leaf,area,Function.comp_apply,delta,
    solidWave,meet,hn,false_and,if_false,zero_mul,integral_zero,add_zero]

theorem delta_eq (r : Rig) (q : ℝ) (φ : Scalar) :
    surface (mesh r f) (delta q) φ = q * exposure r φ := by
  rw [mesh,surface_split,zero_stack,zero_stack,zero_add,zero_add]
  simp only [area,exposure,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (if (shock r.D).n = 1 ∧ 1 < face (shock r.D) y 2 then 2*q else 0) * _ = _
  simp only [show (shock r.D).n = 1 from rfl,eq_self,true_and]
  split_ifs <;> ring

theorem near_solid (h : Sees r φ) :
    ∃ y, ∀ᶠ w in 𝓝 y, 0 < φ (face (shock r.D) w) ∧ 1 < face (shock r.D) w 2 := by
  obtain ⟨t,z,ht⟩ := h.positive
  rw [show junction r t z = face (shock r.D) ![t,1,z] by
    simp [Curved.shock_face,junction]] at ht
  have hc : ∀ᶠ w in 𝓝 (![t,1,z] : Vec), 0 < φ (face (shock r.D) w) :=
    (face_cont _).continuousAt.eventually ht
  obtain ⟨y,ha,hb⟩ := nearby (Q := fun w => 1 < face (shock r.D) w 2)
    hc (fun s => ![t,1+s,z])
    (by apply continuous_pi; intro l; fin_cases l <;> simp <;> fun_prop)
    (by simp) (by intro s hs; simp [Curved.shock_face,hs])
  exact ⟨y,ha.and (((continuous_apply _).comp (face_cont _)).continuousAt.eventually
    (eventually_gt_nhds hb))⟩

theorem strictly_seen (h : Sees r φ) : 0 < exposure r φ := by
  have hm : MeasurableSet {z : Vec | 1 < face (shock r.D) z 2} := (isOpen_lt continuous_const
    ((continuous_apply _).comp (face_cont _))).measurableSet
  have hn : Nice (fun y => if 1 < face (shock r.D) y 2 then (2 : ℝ) else 0) :=
    Nice.choose hm (nice continuous_const) (nice continuous_const)
  have hi := area_able (shock r.D) hn h.bounded h.compact
  apply (integral_pos_iff_support_of_nonneg (fun _ =>
    mul_nonneg (ite_nonneg zero_le_two le_rfl) (h.nonneg _)) hi).mpr
  obtain ⟨y,hy⟩ := near_solid h
  apply Measure.measure_pos_of_mem_nhds volume (x := y)
  filter_upwards [hy] with z hz
  change (if 1 < face (shock r.D) z 2 then (2 : ℝ) else 0) * _ ≠ 0
  rw [if_pos hz.2]
  exact (mul_pos zero_lt_two hz.1).ne'

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.zero_stack
#print axioms Kasumi.Impact.Atlas.Rail.Stability.delta_eq
#print axioms Kasumi.Impact.Atlas.Rail.Stability.near_solid
#print axioms Kasumi.Impact.Atlas.Rail.Stability.strictly_seen
