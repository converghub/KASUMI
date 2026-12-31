import ImpactDiffuseFrontWindow

/-!
Exact signed-measure evaluation on arbitrary Borel sets follows from recoverability, since
this entire population is hidden and diffuse.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry Observation

variable {D : Regime} (P : Protocol (experiment D)) (s : Gauge (experiment D))

def response (s : Gauge (experiment D)) (B : Set Plane) : ℝ :=
  (recorded (experiment D) (s true).φ).real B - (recorded (experiment D) (s false).φ).real B

def accessible (V : Set Plane) :=
  Recovered (panel P s) (contrast P none) (matrix P)
    (Observation.hidden positive (coverage P) ∩ V)

theorem unrestricted : accessible P s univ ↔ solvable P s := by
  rw [accessible,inter_univ]
  rfl

theorem panel_restrict (w : Column P → ℝ) :
    (halfPopulation (panel P s) w).restrict (Observation.hidden positive (coverage P)) =
      halfPopulation (panel P s) w := by
  have he (i : Column P) : (panel P s i).restrict (Observation.hidden positive (coverage P)) =
      panel P s i := by
    haveI : NoAtoms (panel P s i) := atomless D _
    rw [remove_null P ((probes P).finite_toSet.measure_zero _)]
    exact hidden_population D _
  rw [← restriction,show (fun i => (panel P s i).restrict
    (Observation.hidden positive (coverage P))) = _ from funext he]

theorem compatible_mass {V B : Set Plane} (hv : IsOpen V) (h : MeasurableSet B) (hu : B ⊆ V) :
    Allowed (panel P s) (Observation.hidden positive (coverage P) ∩ V)
      (fun i => (panel P s i).real B) := by
  intro w hw
  unfold Observation.Balanced at hw
  rw [inter_comm,← Measure.restrict_restrict hv.measurableSet,
    ← Measure.restrict_restrict hv.measurableSet,panel_restrict,panel_restrict] at hw
  have he := congrArg (fun μ : Measure Plane => μ B) hw
  simp only [Measure.restrict_apply h,inter_eq_self_of_subset_left hu] at he
  haveI : ∀ i, IsFiniteMeasure (panel P s i) := panel_finite P s
  have hg (i : Column P) : Integrable (B.indicator (fun _ => (1:ℝ))) (panel P s i) :=
    (integrable_const _).indicator h
  have hm := dot_moment (panel P s) w hg
  simpa only [moment,integral_indicator h,setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,he,sub_self] using hm

theorem mass_row (B : Set Plane) (j : Calorimetry.Row P) :
    contrast P j ⬝ᵥ (fun i => (panel P s i).real B) =
      response (selectGauge P s j) B := by
  rw [contrast,sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]
  rfl

theorem on_patch {V : Set Plane} (hv : IsOpen V) (h : accessible P s V) :
    ∃ c : Index P → ℝ, ∀ B : Set Plane, MeasurableSet B → B ⊆ V →
      response s B = ∑ i, c i * response ((windows P).get i) B := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun B hB hU => ?_⟩
  have hm := formula (panel P s) (contrast P none) (matrix P) (compatible_mass P s hv hB hU) hc
  simp only [matrix,mass_row,selectGauge] at hm
  exact hm

theorem linear_reading (h : solvable P s) :
    ∃ c : Index P → ℝ, ∀ B : Set Plane, MeasurableSet B →
      response s B = ∑ i, c i * response ((windows P).get i) B := by
  obtain ⟨c,hc⟩ := on_patch P s isOpen_univ ((unrestricted P s).mpr h)
  exact ⟨c,fun B hB => hc B hB (subset_univ _)⟩

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.unrestricted
#print axioms Kasumi.Impact.Atlas.DiffuseFront.panel_restrict
#print axioms Kasumi.Impact.Atlas.DiffuseFront.compatible_mass
#print axioms Kasumi.Impact.Atlas.DiffuseFront.mass_row
#print axioms Kasumi.Impact.Atlas.DiffuseFront.on_patch
#print axioms Kasumi.Impact.Atlas.DiffuseFront.linear_reading
