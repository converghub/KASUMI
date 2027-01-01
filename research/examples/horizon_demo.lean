import horizon_domains
import horizon_grid
import free_contact

noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open Set MeasureTheory Filter Traction
open scoped Topology

variable {m : Motion} {v : Vec → Vec} {b : Body} {t c T a d : ℝ} {W : ℝ × Vec → Vec}

/-- The solid mask, reference water level, and grid in solvers.horizon_shear. -/
def inclusion : Set Vec := Icc (fun _ => -(3:ℝ)/4) (fun _ => -(1:ℝ)/4)

def testBody : Body := Contact.cube {x | x 0 ≤ 0} inclusion
  (isClosed_le (continuous_apply _) continuous_const).measurableSet isClosed_Icc.measurableSet

theorem submerged (x : Vec) (hx : x ∈ closure testBody.solid) : x 1 < 0 ∧ x 2 < 0 := by
  have hy : x ∈ inclusion := closure_minimal (show testBody.solid ⊆ inclusion from
    inter_subset_right) isClosed_Icc hx
  exact ⟨(hy.2 1).trans_lt (by norm_num),(hy.2 2).trans_lt (by norm_num)⟩

def sample (x : ℝ) : Vec := ![x,1/16,1/16]

theorem in_box {x : ℝ} (hx : x ∈ Icc 0 1) : sample x ∈ testBody.region := by
  change sample x ∈ Metric.closedBall (0 : Vec) 1
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> norm_num [sample,Real.norm_eq_abs,abs_of_nonneg hx.1,hx.2]

theorem interface :
    sample 0 ∈ frontier testBody.liquid ∩ frontier testBody.gas := by
  have hw : sample 0 ∈ testBody.liquid := by
    refine ⟨⟨in_box ⟨le_rfl,zero_le_one⟩,show (0:ℝ) ≤ 0 from le_rfl⟩,fun hs => ?_⟩
    have hn : (0:ℝ) ≤ -1/4 := (show sample 0 ∈ inclusion from hs).2 0
    norm_num at hn
  have hg : sample 0 ∈ closure testBody.gas := by
    have hf : Continuous sample := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [sample] <;> fun_prop
    have ha : sample '' Ioc (0:ℝ) 1 ⊆ testBody.gas := by
      rintro _ ⟨x,hx,rfl⟩
      refine ⟨in_box ⟨hx.1.le,hx.2⟩,?_⟩
      rintro (hle|hs)
      · exact (not_le.mpr hx.1) hle
      · have hh : x ≤ -1/4 := (show sample x ∈ inclusion from hs).2 0
        linarith [hx.1]
    refine closure_mono ha (image_closure_subset_closure_image hf ⟨0,?_,rfl⟩)
    rw [closure_Ioc zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have hd := testBody.partition.2.1
  rw [frontier_eq_closure_inter_closure,frontier_eq_closure_inter_closure]
  exact ⟨⟨subset_closure hw,closure_mono (fun _ hx => Set.disjoint_left.mp hd hx) hg⟩,
    ⟨hg,subset_closure (Set.disjoint_left.mp hd.symm hw)⟩⟩

theorem sharp_demo (h : Evolution m testBody 1 (1/2) (Shear.v 1)) :
    let x := sample 0
    let g := Shear.reconstruct 0 (1/8) 0 (1/8) 1
    m.pos (1/2) x ∈ frontier (m.pos (1/2) '' testBody.liquid) ∩
      frontier (m.pos (1/2) '' testBody.gas) ∧
    volume (m.pos (1/2) '' testBody.solid) = ENNReal.ofReal (27/8) * volume testBody.solid ∧
    ‖g.pos (1/2) x - m.pos (1/2) x‖ = 1/512 ∧
    ‖g.vel (1/2) x - m.vel (1/2) x‖ = 1/256 := by
  have hx := in_box (left_mem_Icc.mpr zero_le_one)
  have ht : (1/2:ℝ) ∈ Icc 0 (1/2) := right_mem_Icc.mpr (by norm_num)
  have hb : testBody.region.Nonempty := ⟨_,hx⟩
  have ha := shear_admissible submerged hb ht.1 h
  have hf {S R : Set Vec} := phases (S := S) (R := R) ha (Shear.data submerged 1) hb (by norm_num) ht
  have hr : testBody.solid ⊆ testBody.region := inter_subset_left
  have hl : testBody.liquid ⊆ testBody.region := fun _ hy => hy.1.1
  have hd := testBody.compact.measurableSet
  have hj := (hf hl (show testBody.gas ⊆ testBody.region from diff_subset)
    ((hd.inter testBody.wet).diff testBody.hard)).1
  have hv := (hf hr hr (hd.inter testBody.hard)).2
  have he := Shear.pointwise_sharp (a := 0) (u := 1/8) (p := 0) (q := 1/8)
    ha submerged ht hx (by norm_num) le_rfl (by norm_num [sample])
    (by norm_num) le_rfl (by change (1:ℝ)/16 = (0+1/8)/2; norm_num)
  rw [hj]
  refine ⟨mem_image_of_mem _ interface,?_,?_⟩
  · norm_num [dilation] at hv
    exact hv
  · norm_num [Shear.radius] at he
    exact he

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.submerged
#print axioms Kasumi.FreeBoundary.Horizon.in_box
#print axioms Kasumi.FreeBoundary.Horizon.interface
#print axioms Kasumi.FreeBoundary.Horizon.sharp_demo
