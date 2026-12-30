import ImpactRimHeat

/-! A shock probe seeing the extra liquid measures strictly less reversible
work after the pressure shift. The same correction to its caloric reading
leaves each heat channel unchanged. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X) (y : Vec)

theorem work_integral (φ : Scalar) :
    work r f c φ =
      area (shock r.D) (fun z => 2 * (wave r f c (face (shock r.D) z)).work) φ := by
  have hv : Flow.component (mesh r f c) compression φ = 0 := by
    have hz : bulk (mesh r f c) compression = 0 := by
      funext z
      refine every_select (extend r f c (P := fun m => compression m z = 0)
        (Rail.regions r f (fun n => (Rail.air_rates r f n z).2.2)
          (fun l n => Rail.layer_work r l n z)) (fun n => ?_)) z
      exact congrFun (Offset.compression_zero (gap c) f r.p (sideState r n) r.D) z
    simp [Flow.component,hz,volumeTerm]
  have hs (n : Bool) (ψ : Scalar) :
      surface (stack r f c n) (surfaceRate r f c Flow.Rates.work) ψ = 0 := by
    rw [stack_eq _ _ _ _ _ _ (fun _ => mul_zero _),Rail.stack_surface _ _ _ _ _ rfl]
    simp [Rail.slipRate,Flow.physical,area]
  have he : surfaceRate r f c Flow.Rates.work ∘ longitudinalFace r f c =
      fun z => 2 * (wave r f c (face (shock r.D) z)).work := by
    funext z
    simp [surfaceRate,front_load,Fintype.sum_bool,two_mul]
  unfold longitudinalFace at he
  rw [work,Flow.work,hv,zero_add]
  change surface (mesh r f c) (surfaceRate r f c Flow.Rates.work) φ = _
  rw [mesh,surface_split,hs,hs,he,zero_add,zero_add]

theorem work_lower (hx : level (graph c) x ≤ 0) :
    (wave r f c x).work < (Rail.wave r f x).work := by
  rw [wave,if_pos hx,Rail.wave,if_pos (below c _ hx).le,Offset.wave_work,Offset.work_formula]
  change _ < 1 * Crossing.work f r.p r.D x
  rw [one_mul,Crossing.work_formula,Offset.workFactor]
  apply mul_lt_mul_of_pos_right _ (f.pos _)
  have h := Crossing.compression r.p
  have he : 1 / (Crossing.down r.p).m < 1 :=
    (div_lt_iff₀ (zero_lt_one.trans h)).mpr (by rwa [one_mul])
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg
    (mul_pos (zero_lt_one.trans r.p.incident) (gap_pos c)) (sub_neg.mpr he))

theorem work_weak : (wave r f c x).work ≤ (Rail.wave r f x).work := by
  by_cases h : level (graph c) x ≤ 0
  · exact (work_lower r f c x h).le
  rw [wave,if_neg h]

theorem work_reduced {φ : Scalar} (hp : Test φ) (hn : 0 ≤ φ)
    (hy : 0 < φ (face (shock r.D) y)) (hl : level (graph c) (face (shock r.D) y) < 0) :
    work r f c φ < Rail.work r f φ := by
  have hg : Continuous (fun z => (Curved.waveRate f r.p r.D z).work) := by
    simp only [Curved.waveRate,Flow.physical,Crossing.work_formula,one_mul]
    exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _))
  have ho : Continuous (fun z => (Offset.waveRate (gap c) f r.p r.D z).work) := by
    simp only [Offset.wave_work]
    exact Offset.work_continuous _ _ _ _
  have hi (g : Scalar) (hg' : Nice g) :=
    area_able (shock r.D) ((nice (continuous_const (y := (2:ℝ)))).mul
      (hg'.comp (face_cont (shock r.D)))) (nice hp.smooth.continuous) hp.cpt
  have a := hi _ (Rail.wave_nice r f Flow.Rates.work hg)
  have b := hi _ (wave_nice r f c Flow.Rates.work ho hg)
  rw [work_integral,Rail.work_integral,area,area,←sub_pos,←integral_sub a b]
  apply (integral_pos_iff_support_of_nonneg (fun z => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (work_weak r f c _) zero_le_two) (hn _))) (a.sub b)).mpr
  apply Measure.measure_pos_of_mem_nhds volume (x := y)
  filter_upwards [(hp.smooth.continuous.comp (face_cont (shock r.D))).continuousAt.eventually
    (eventually_gt_nhds hy),((level_smooth (graph c)).continuous.comp
      (face_cont (shock r.D))).continuousAt.eventually (eventually_lt_nhds hl)] with z hz he
  exact (sub_pos.mpr (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (work_lower r f c _ he.le) zero_lt_two) hz)).ne'

theorem reading_shift {φ : Scalar} (hp : Test φ) (hs : Function.support φ ⊆ domain r c) :
    Rail.reading r f φ - reading r f c φ = Rail.work r f φ - work r f c φ := by
  have h := five r f c hp hs
  rw [heats_eq,←Rail.five r f hp (hs.trans inter_subset_left)] at h
  linarith only [h]

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.work_integral
#print axioms Kasumi.Impact.Atlas.Rim.work_lower
#print axioms Kasumi.Impact.Atlas.Rim.work_weak
#print axioms Kasumi.Impact.Atlas.Rim.work_reduced
#print axioms Kasumi.Impact.Atlas.Rim.reading_shift
