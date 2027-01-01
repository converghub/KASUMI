import free_grid
import free_contact

/-! A three-dimensional test with a spherical inclusion and a water
surface bending into the gas. One material interface label realizes
the full reconstruction error in an eighth-width cell. -/
noncomputable section
namespace Kasumi.FreeBoundary.Benchmark
open Coupled hiding elastic
open Set MeasureTheory Grid

def radiusSq (x : Vec) := (x 0 + 1/2)^2 + (x 1 + 1/2)^2 + (x 2)^2
def sphereBody : Set Vec := {x | radiusSq x ≤ 1/16}

theorem sphere_closed : IsClosed sphereBody := by
  unfold sphereBody radiusSq
  exact isClosed_le (by fun_prop) continuous_const

def box := Contact.cube {x | x 0 ≤ 0} sphereBody
  (isClosed_le (continuous_apply _) continuous_const).measurableSet sphere_closed.measurableSet

theorem under {x : Vec} (hx : x ∈ sphereBody) : x 0 ≤ -1/4 ∧ x 1 ≤ -1/4 := by
  change (x 0 + 1/2)^2 + (x 1 + 1/2)^2 + (x 2)^2 ≤ 1/16 at hx
  constructor <;> nlinarith [sq_nonneg (x 0 + 1/2),sq_nonneg (x 1 + 1/2),sq_nonneg (x 2),
    sq_nonneg (x 0 + 1/4),sq_nonneg (x 1 + 1/4)]

theorem submerged (x : Vec) (hx : x ∈ closure box.solid) : x 1 < 0 :=
  (under (closure_minimal (show box.solid ⊆ sphereBody from inter_subset_right)
    sphere_closed hx)).2.trans_lt (by norm_num)

def point (z y : ℝ) : Vec := ![z,y,0]

theorem label {z y : ℝ} (hz : |z| ≤ 1) (hy : |y| ≤ 1) : point z y ∈ box.region := by
  change point z y ∈ Metric.closedBall (0 : Vec) 1
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> simp [point,Real.norm_eq_abs,hz,hy]

theorem inclusion : point (-1/2) (-1/2) ∈ box.solid := by
  refine ⟨label (by norm_num [abs_le]) (by norm_num [abs_le]),?_⟩
  change radiusSq (point (-1/2) (-1/2)) ≤ 1/16
  change ((-1/2:ℝ) + 1/2)^2 + (-1/2 + 1/2)^2 + 0^2 ≤ 1/16
  norm_num

theorem waterline {y : ℝ} (hy : |y| ≤ 1) :
    point 0 y ∈ frontier box.liquid ∩ frontier box.gas := by
  have hw : point 0 y ∈ box.liquid := by
    refine ⟨⟨label (by norm_num) hy,by change (0:ℝ) ≤ 0; exact le_rfl⟩,fun hs => ?_⟩
    have hn := (under (x := point 0 y) hs).1
    norm_num [point] at hn
  have hg : point 0 y ∈ closure box.gas := by
    have hf : Continuous (fun z => point z y) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [point] <;> fun_prop
    have ha : (fun z => point z y) '' Ioc (0:ℝ) 1 ⊆ box.gas := by
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨label (by rw [abs_of_pos hz.1]; exact hz.2) hy,?_⟩
      rintro (hle|hs)
      · exact (not_le.mpr hz.1) hle
      · have hh : z ≤ -1/4 := (under (x := point z y) hs).1
        linarith [hz.1]
    refine closure_mono ha (image_closure_subset_closure_image hf ⟨0,?_,rfl⟩)
    rw [closure_Ioc zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have hd := box.partition.2.1
  rw [frontier_eq_closure_inter_closure,frontier_eq_closure_inter_closure]
  exact ⟨⟨subset_closure hw,closure_mono (fun _ hx => Set.disjoint_left.mp hd hx) hg⟩,
    ⟨hg,subset_closure (Set.disjoint_left.mp hd.symm hw)⟩⟩

theorem exists_run : ∃ m : Motion, m.Flow box bend 1 (1/2) :=
  (flow_iff (bend_quiet submerged) ⟨_,inclusion.1⟩ (by norm_num)).mpr (by norm_num [dilation])

variable {m : Motion}

theorem bent_interface (h : m.Flow box bend 1 (1/2)) {y : ℝ} (hy : |y| ≤ 1) :
    point (g y / 2) (3*y/2) ∈ frontier (m.pos (1/2) '' box.liquid) ∩
      frontier (m.pos (1/2) '' box.gas) := by
  have ht : (1/2:ℝ) ∈ Icc 0 (1/2) := right_mem_Icc.mpr (by norm_num)
  have hp : 0 < dilation 1 (1/2) := by norm_num [dilation]
  have ha : box.liquid ⊆ box.region := fun _ h => h.1.1
  have hb : box.gas ⊆ box.region := diff_subset
  rw [(h.transported (bend_quiet submerged) ht hp ha hb).2.1]
  refine ⟨point 0 y,waterline hy,?_⟩
  rw [(h.trajectory (bend_quiet submerged) ht hp (label (by norm_num) hy)).1]
  funext i
  fin_cases i <;>
    norm_num [point,bend,Drift.flight,Drift.transverse,Drift.cross,Pi.single_apply,dilation] <;> ring

theorem measured (h : m.Flow box bend 1 (1/2)) :
    volume (m.pos (1/2) '' box.solid) = ENNReal.ofReal (27/8) * volume box.solid ∧
      ‖(reconstruct 0 (1/8) 1).pos (1/2) (point 0 (1/16)) - m.pos (1/2) (point 0 (1/16))‖ =
        1/512 ∧
      ‖(reconstruct 0 (1/8) 1).vel (1/2) (point 0 (1/16)) - m.vel (1/2) (point 0 (1/16))‖ =
        1/256 := by
  have ht : (1/2:ℝ) ∈ Icc 0 (1/2) := right_mem_Icc.mpr (by norm_num)
  have hp : 0 < dilation 1 (1/2) := by norm_num [dilation]
  have ha : box.solid ⊆ box.region := inter_subset_left
  constructor
  · have he := (h.transported (bend_quiet submerged) ht hp ha ha).2.2
      (box.compact.measurableSet.inter box.hard)
    norm_num [dilation] at he ⊢
    exact he
  · have hx : point 0 (1/16) ∈ box.region := label (by norm_num [abs_le]) (by norm_num [abs_le])
    have he := pointwise_sharp h submerged ht hx (a := 0) (u := 1/8) (by norm_num)
      le_rfl (by norm_num [point])
    norm_num at he
    exact he

end Kasumi.FreeBoundary.Benchmark
end
#print axioms Kasumi.FreeBoundary.Benchmark.sphere_closed
#print axioms Kasumi.FreeBoundary.Benchmark.under
#print axioms Kasumi.FreeBoundary.Benchmark.submerged
#print axioms Kasumi.FreeBoundary.Benchmark.label
#print axioms Kasumi.FreeBoundary.Benchmark.inclusion
#print axioms Kasumi.FreeBoundary.Benchmark.waterline
#print axioms Kasumi.FreeBoundary.Benchmark.exists_run
#print axioms Kasumi.FreeBoundary.Benchmark.bent_interface
#print axioms Kasumi.FreeBoundary.Benchmark.measured
