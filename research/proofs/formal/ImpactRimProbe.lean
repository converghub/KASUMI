import ImpactRimControl
import ImpactRimSurface
import ImpactRimWork

/-! One nonnegative test equals one on a segment of the shock running
from the offset liquid to the sliding contact. It detects the capillary
load, the change in work and each of the five heat sources. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X) (y : Vec)

open Control

def span (T : ℝ) := cell (slab 0 T (chamber r c T))

theorem center : Cylinder.height c.R 0 = -1-c.R := by
  rw [Cylinder.height_eq c.R 0 (by rw [abs_zero]; exact half_pos c.radius)]
  simp [Real.sqrt_sq c.radius.le]

theorem normal_pairing {φ : Scalar} (hp : Test φ) (hs : Function.support φ ⊆ domain r c) :
    Surface.pairing (sheet c) (Surface.momentumFlow (energy c) 1) φ =
      area (graph c) (fun _ => gap c) φ := by
  rw [Surface.force_work _ _ hp]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change Surface.force (energy c) z 1 * φ (face (graph c) z) = gap c * φ (face (graph c) z)
  by_cases h : φ (face (graph c) z) = 0
  · rw [h,mul_zero,mul_zero]
  have hz : |face (graph c) z 3| < c.R/2 := (hs h).2
  rw [face_z] at hz
  rw [energy,sheet,Cylinder.force_eq _ _ _ _ hz,Pi.smul_apply,smul_eq_mul]
  change gap c * Surface.conormal (sheet c) z (sheet c).k * _ = _
  rw [Surface.conormal,ins_self,mul_one]

theorem normal_pos {φ : Scalar} (hp : Test φ) (hn : 0 ≤ φ)
    (hs : Function.support φ ⊆ domain r c) (hy : 0 < φ (face (graph c) y)) :
    0 < Surface.pairing (sheet c) (Surface.momentumFlow (energy c) 1) φ := by
  rw [normal_pairing r c hp hs]
  have hi := area_able (graph c) (nice (continuous_const (y := gap c)))
    (nice hp.smooth.continuous) hp.cpt
  apply integral_pos_of_integrable_nonneg_nonzero (x := y)
    (continuous_const.mul (hp.smooth.continuous.comp (face_cont (graph c)))) hi
    (fun z => mul_nonneg (gap_pos c).le (hn _))
  exact (mul_pos (gap_pos c) hy).ne'

theorem spanning {T : ℝ} (hT : 0 < T) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ tsupport φ ⊆ span r c T ∧
      ∀ Y ∈ Icc (-3/2-c.R) 1, φ (Rail.station r T Y) = 1 := by
  have hc : Continuous (Rail.station r T) := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [Rail.station] <;> fun_prop
  have hi : Rail.station r T '' Icc (-3/2-c.R) 1 ⊆ span r c T := by
    rintro _ ⟨Y,hY,rfl⟩
    exact contains hT (by linarith [hY.1]) (by linarith [hY.2])
      (by rw [abs_zero]; exact half_pos c.radius)
  obtain ⟨ψ,hψ,hs,he⟩ := local_plateau (cell_open _) (isCompact_Icc.image hc) hi
  refine ⟨ψ * ψ,⟨hψ.smooth.mul hψ.smooth,hψ.cpt.mul_right⟩,fun _ => mul_self_nonneg _,
    tsupport_mul_subset_left.trans hs,fun Y hY => ?_⟩
  rw [Pi.mul_apply,he _ (mem_image_of_mem _ hY),one_mul]

theorem detects {T : ℝ} (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ tsupport φ ⊆ span r c T ∧
      φ (crossing r c (T/2) 0) = 1 ∧ φ (Rail.junction r (T/2) 0) = 1 ∧
      0 < Surface.pairing (sheet c) (Surface.momentumFlow (energy c) 1) φ ∧
      (∫ x, Wedge.work φ (readout (mesh r f c) (Flow.summed (.impulse 1))) x) < 0 ∧
      work r f c φ < Rail.work r f φ ∧ reading r f c φ < Rail.reading r f φ ∧
      reading r f c φ - work r f c φ = ∑ l, heats r f c φ l ∧
      (∀ l, 0 < heats r f c φ l) := by
  obtain ⟨φ,hp,hn,hk,he⟩ := spanning r c hT
  have hu := hk.trans (sample (c := c) hT ht).inside
  have hs := (subset_tsupport φ).trans hu
  have hm : φ (crossing r c (T/2) 0) = 1 := by
    apply he (Cylinder.height c.R 0)
    rw [center]
    constructor <;> linarith [c.radius]
  have hj : φ (Rail.junction r (T/2) 0) = 1 :=
    he 1 ⟨by linarith [c.radius],le_rfl⟩
  have h₁ : face (graph c) ![T/2,r.D*(T/2),0] = crossing r c (T/2) 0 := by
    funext k
    fin_cases k
    · exact ins_other (2 : Slot) _ _ 0
    · exact ins_other (2 : Slot) _ _ 1
    · exact face_y _ _
    exact face_z _ _
  have hf := normal_pos r c ![T/2,r.D*(T/2),0] hp hn hs (by rw [h₁,hm]; exact one_pos)
  have hd := (summed r f c hp hu).2.1 1
  have hw := work_reduced r f c ![T/2,-3/2-c.R,0] hp hn (by
    rw [Curved.shock_face]
    change 0 < φ (Rail.station r T (-3/2-c.R))
    rw [he _ ⟨le_rfl,by linarith [c.radius]⟩]
    exact one_pos) (by
    simp only [Curved.shock_face,level_eq]
    change -3/2-c.R - Cylinder.height c.R 0 < 0
    rw [center]
    linarith)
  have hq := intersection (f := f) c hp hn hs (T/2) 0 (by rw [hj]; exact one_pos)
  exact ⟨φ,hp,hn,hk,hm,hj,hf,by linarith only [hf,hd],hw,
    by linarith only [hw,reading_shift r f c hp hs],hq.1,hq.2.1⟩

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.center
#print axioms Kasumi.Impact.Atlas.Rim.normal_pairing
#print axioms Kasumi.Impact.Atlas.Rim.normal_pos
#print axioms Kasumi.Impact.Atlas.Rim.spanning
#print axioms Kasumi.Impact.Atlas.Rim.detects
