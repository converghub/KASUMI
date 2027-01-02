import medium_swell_pulse

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def volumeFloor (U : ℝ) :=
  max (1 - Real.sqrt (3*U^2/16)) (Real.exp ((-8 - U^2/2)/4))

theorem floor_positive (U : ℝ) : 0 < volumeFloor U :=
  (Real.exp_pos _).trans_le (le_max_right ..)

variable {M T t : ℝ} {x : ℝ → State Ocean}
    (hx : OrdinaryMotion (swell M) 0 0 T x) (ht : t ∈ Icc 0 T)
include hx ht

theorem swell_limits :
    volumeFloor (incident M) ≤ 1 - |streamPick (x t).1 0| ∧
    8/3 * (streamPick (x t).1 0)^2 + heat (x t).2.2 + (x t).2.2.2.1 ≤ (incident M)^2/2 := by
  have hg : (x t).1 ∈ Good swellL lake.region := (hx.2 _ ht).1
  have hp := ordinary_positive swellL lake ((x t).2.1 - swellWind M)
  have hh := (le_max_left ..).trans (swell_coercive hg)
  have hb := swell_budget hx ht
  obtain ⟨hl,hs,_⟩ := losses hx ht
  have hn : 0 ≤ heat (x t).2.2 := add_nonneg (Finset.sum_nonneg (fun i _ => hl i)) hs
  refine ⟨max_le ?_ ?_,by linarith only [hp,hh,hb]⟩
  · apply sub_le_sub_left
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith only [hn,hs,hp,hh,hb]
  · rw [show (-8 - (incident M)^2/2)/4 = (8-(16+(incident M)^2/2))/4 by ring]
    exact swell_floor hg (by linarith only [hp,hn,hs,hb])

theorem swell_geometry (p : Vec) (hp : p ∈ lake.region) :
    volumeFloor (incident M) ≤ vol swellL (x t).1 p ∧
    vol swellL (x t).1 p ≤ 2 - volumeFloor (incident M) := by
  have hl := (swell_limits hx ht).1
  have ha : |streamPick (x t).1 0 * p 0| ≤ |streamPick (x t).1 0| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (lake_first hp)
  rw [swell_volume]
  constructor <;> linarith only [hl,(abs_le.mp ha).1,(abs_le.mp ha).2]

theorem swell_surface (u : ℝ) (hu : |u| ≤ 1) :
    place swellL (x t).1 (Benchmark.point u 0) ∈
      frontier (place swellL (x t).1 '' lake.liquid) ∩
      frontier (place swellL (x t).1 '' lake.gas) := by
  have hg : (x t).1 ∈ Good swellL lake.region := (hx.2 t ht).1
  rw [disjoint_front (A:=lake.liquid) (B:=lake.gas) _ lake.compact
    (swell_injective _ ((swell_good _).mp hg)) (fun _ h => h.1.1)
    diff_subset lake.partition.2.1.symm]
  exact mem_image_of_mem _ (surface_line hu)

omit hx ht in
theorem mach_two_floor : 566987/1000000 ≤ volumeFloor (incident 2) := by
  refine le_trans ?_ (le_max_left ..)
  have h : Real.sqrt (3*(incident 2)^2/16) ≤ 433013/1000000 := by
    rw [Real.sqrt_le_iff]
    norm_num [incident]
  linarith

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.floor_positive
#print axioms Kasumi.FreeBoundary.Medium.swell_limits
#print axioms Kasumi.FreeBoundary.Medium.swell_geometry
#print axioms Kasumi.FreeBoundary.Medium.swell_surface
#print axioms Kasumi.FreeBoundary.Medium.mach_two_floor
