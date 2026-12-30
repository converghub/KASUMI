import ImpactArcObserverFamily

/-! Resolve the signed-measure condition on the entire inaccessible set using a scalar mass calculation. Repeated tests and negative weights are allowed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

open Rail.Window (boundary)
open Reinforced (experiment)
variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S) (v : Models r)

open Envelope.Observation (moment residual_eval)
variable (P : Protocol (scene f c h v)) (s : Gauge (scene f c h v))

def mass (u : Sensor (scene f c h v)) := flux r * exposure r u.φ
def gain (u : Gauge (scene f c h v)) := mass f c h v (u true) - mass f c h v (u false)

theorem mass_nonneg (u : Sensor (scene f c h v)) : 0 ≤ mass f c h v u :=
  mul_nonneg (positive_flux r).le (exposure_nonneg f c h v u)

theorem contrast_mass (j : Calorimetry.Row P) :
    contrast P j ⬝ᵥ atom P s (hidden r) = gain f c h v (selectGauge P s j) := by
  simp only [contrast,sub_dotProduct,single_dotProduct,one_mul,atom,panel,
    measured f c h v,mem_singleton_iff,if_pos rfl]
  rfl

theorem moment_eq (G : Plane → ℝ) :
    moment (panel P s) G = G (hidden r) • atom P s (hidden r) := by
  ext i
  rw [moment,Pi.smul_apply,smul_eq_mul,atom,panel,measured f c h v,
    dirac f c h v,integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (mul_nonneg (positive_flux r).le (exposure_nonneg f c h v _))]
  simp [mul_comm]

theorem uncovered : hidden r ∈ unresolved P ↔ hidden r ∉ probes P := by
  rw [unresolved,coverage_gap,mem_diff]
  exact and_iff_right (missing r)

theorem balanced_iff (b : Column P → ℝ) :
    Observation.Balanced (panel P s) b (unresolved P) ↔
    hidden r ∈ probes P ∨ b ⬝ᵥ atom P s (hidden r) = 0 := by
  haveI := panel_finite P s
  constructor
  · intro hb
    by_cases he : hidden r ∈ probes P
    · exact .inl he
    have hu := (uncovered f c h v P).mpr he
    have hm : MeasurableSet (unresolved P) :=
      (Observation.hidden_open positive_open).measurableSet
    let G := (unresolved P).indicator (fun _ : Plane => (1:ℝ))
    have hf (i) : Integrable G (panel P s i) := (integrable_const _).indicator hm
    have ht := Observation.dot_moment (panel P s) b hf
    change b ⬝ᵥ moment _ _ = _ at ht
    have hg : G (hidden r) = 1 := indicator_of_mem hu _
    unfold Observation.Balanced at hb
    rw [moment_eq f c h v P s,hg,one_smul] at ht
    unfold G at ht
    rw [integral_indicator hm,integral_indicator hm,hb,sub_self] at ht
    exact .inr ht
  intro hb
  refine (Observation.annihilate _ _ (Observation.hidden_open positive_open)).mp ?_
  intro G hG
  change b ⬝ᵥ moment _ _ = 0
  rw [moment_eq f c h v P s,dotProduct_smul,smul_eq_mul]
  rcases hb with he|he
  · exact mul_eq_zero_of_left ((not_mem_tsupport_iff_eventuallyEq.mp
      (show hidden r ∉ tsupport G from fun hu =>
        (uncovered f c h v P).mp (hG.2.2 hu) he)).eq_of_nhds) _
  rw [he,mul_zero]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.mass_nonneg
#print axioms Kasumi.Impact.Atlas.ArcObserver.contrast_mass
#print axioms Kasumi.Impact.Atlas.ArcObserver.moment_eq
#print axioms Kasumi.Impact.Atlas.ArcObserver.uncovered
#print axioms Kasumi.Impact.Atlas.ArcObserver.balanced_iff
