import ImpactSurveyScans
import ImpactTrackingLensInstances

/-! The stopped outputs need neither a heat reading nor a second spatial grid. Signed admissibility and the viscosity ratio give falsification checks for imported data. -/
noncomputable section
namespace Kasumi.Impact.Port.SurveyApp
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas Atlas.Cylinder
open Rail.AppMaterial (Inputs Legal rig vessel)
open TrackingLens (amount amount_pos duration_pos duration_le signal app_response rate rate_mem)
open Design (Grid Channel)

variable {z : Inputs} (e : Legal z) {q p r t : ℝ} {m n j : ℕ}

def frozen (d : Grid) : Grid := {d with j := 0}
def second (d : Grid) : Grid :=
  ⟨d.m,2*d.n,0,d.layers,Nat.mul_pos (by decide) d.steps⟩

def outputs (e : Legal z) (d : Grid) : Triple :=
  ![output e d,output e (frozen d),output e (second d)]

theorem as_samples (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (d : Grid) :
    outputs e d =
      samples (meshStep z.duration d.n) d.m d.n d.j (heaters e q) := by
  rw [outputs,actual e hq,actual e hq,actual e hq,as_eight e hq,as_eight e hq,as_eight e hq]
  simp only [second,frozen,half_step,samples]

theorem three_exact (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (d : Grid)
    (hj : 0 < d.j) :
    infer (meshStep z.duration d.n) d.n d.j (outputs e d) = triple (book e q d) := by
  rw [as_samples e hq,as_eight e hq]
  exact three (div_pos (duration_pos e) (Nat.cast_pos.mpr d.steps)) d.steps hj d.m _

theorem stopped_bound (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (d : Grid)
    (hj : 0 < d.j) {y a : Triple} (hy : ∀ i, |y i-outputs e d i| ≤ a i) (i : Fin 3) :
    |infer (meshStep z.duration d.n) d.n d.j y i-triple (book e q d) i| ≤
      cost (rows (meshStep z.duration d.n) d.n d.j i) a := by
  rw [←three_exact e hq d hj]
  exact radius (div_pos (duration_pos e) (Nat.cast_pos.mpr d.steps)) d.steps hj hy i

theorem all_pos (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) :
    ∀ i, 0 < heaters e q i := by
  obtain ⟨_,_,_,_,_,_,_,_,he,_,_,_,h₀,h₁,h₂,h₃,h₄⟩ := TrackingLens.app_result e hq
  unfold heaters
  rw [he]
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  exact h₄

theorem ratio_range (q : ℝ) :
    7*(heaters e q 2) ≤ 2*(heaters e q 3) ∧ heaters e q 3 < 7*(heaters e q 2) := by
  obtain ⟨_,hf,hs,_⟩ := TrackingLens.app_shear e q
  have hl := load_pos e
  unfold load at hl
  have hk : 0 < (z.stiffness:ℝ) := (rig e).d.stiffness
  have ht := duration_pos e
  have hc : (z.duration:ℝ)*z.stiffness ≤ z.nu := (le_div_iff₀ hk).mp (duration_le e)
  change 7*(Rail.AppMaterial.read e q).fluid ≤ 2*(Rail.AppMaterial.read e q).solid ∧
    (Rail.AppMaterial.read e q).solid < 7*(Rail.AppMaterial.read e q).fluid
  rw [hf,hs]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hc (mul_pos hl ht).le]
  linarith only [mul_pos (mul_pos hl hk) (sq_pos_of_pos ht)]

end Kasumi.Impact.Port.SurveyApp
#print axioms Kasumi.Impact.Port.SurveyApp.as_samples
#print axioms Kasumi.Impact.Port.SurveyApp.three_exact
#print axioms Kasumi.Impact.Port.SurveyApp.stopped_bound
#print axioms Kasumi.Impact.Port.SurveyApp.all_pos
#print axioms Kasumi.Impact.Port.SurveyApp.ratio_range
