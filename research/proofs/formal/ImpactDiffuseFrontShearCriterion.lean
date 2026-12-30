import ImpactDiffuseFrontShearIsolate

/-!
An exact test for any additional signed detector after arbitrary adaptive experiments on one
material. Only launches at the target relative Mach number can help. Their wave pairs
disappear, their detectors are translated to the target laboratory frame and the remaining
condition is the finite signed-measure reconstruction criterion.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry Observation

variable {w : Medium} (D : Regime) (T : Campaign w) (hw : D.toMedium = w)
variable (s : Gauge (DiffuseFront.experiment D))

include hw in
theorem focus_necessary (G : Plane → ℝ) (h : result T G = result T (energy D)) :
    logbook (focus D T) G = logbook (focus D T) (energy D) := by
  rw [nominal_eq D hw] at h ⊢
  obtain ⟨hv,hp⟩ := (result_match T G).mp h
  exact (replay_focal D T G hw).mpr ⟨fun R hr _ => hv R hr,hp⟩

include hw in
theorem alternative_reading (hm : ¬ solvable (focus D T) s) :
    ∃ H : Plane → ℝ, Observation.Probe (zone D T) H ∧
      ∀ᶠ u : ℝ in 𝓝 0,
        let G := vary (energy D) H u
        Common D.toMedium G ∧ result T G = result T (energy D) ∧
        display s G = display s (energy D) + u := by
  obtain ⟨H,hh,hs⟩ := localized_direction (focus D T) s (zone_open D T)
    (mt (accessible_iff D T _ _).mp hm)
  refine ⟨H,hh,?_⟩
  filter_upwards [hs] with u hu
  obtain ⟨hg,hl,he⟩ := hu
  have hc := common D _ hg.1
  exact ⟨hc,(zone_replay D T hw hc (unaltered D hh u)).mpr hl,he⟩

include hw in
theorem decode_iff :
    (∀ G, Common D.toMedium G → result T G = result T (energy D) →
      display s G = display s (energy D)) ↔ solvable (focus D T) s := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨H,_,hh⟩ := alternative_reading D T hw s hm
    obtain ⟨d,hd,hc⟩ := Metric.mem_nhds_iff.mp hh
    have hp := half_pos hd
    obtain ⟨hg,hl,he⟩ := hc (show d/2 ∈ Metric.ball (0:ℝ) d by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]; exact half_lt_self hd)
    exact hp.ne' (add_eq_left.mp (he.symm.trans (h _ hg hl)))
  intro hs G hg hl
  exact (identifiable (focus D T) s).mpr hs G (hg D rfl ⟨rest,rest⟩).unsheared.accounts.1
    (focus_necessary D T hw G hl)

include hw in
theorem detector_iff (P : Waves) (u : Gauge (experiment D P)) :
    (∀ G, Common D.toMedium G → result T G = result T (energy D) →
      display u G = display u (energy D)) ↔ solvable (focus D T) (reduceGauge u) := by
  simp only [erase_display u]
  exact decode_iff D T hw _

include hw in
theorem band_iff (a b : ℝ) :
    Determines D (result T) a b ↔ solvable (focus D T) (differential D a b) := by
  rw [←decode_iff D T hw]
  constructor
  · intro h G hg hl
    have hx := h G hg hl ⟨rest,rest⟩
    rw [heat_same] at hx
    rw [single_display a b (hg D rfl ⟨rest,rest⟩).unsheared.accounts.1,base_display]
    exact hx
  intro h G hg hl P
  have hx := h G hg hl
  rw [single_display a b (hg D rfl P).unsheared.accounts.1,base_display] at hx
  rw [heat_same]
  exact hx

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.focus_necessary
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.alternative_reading
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.decode_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.detector_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_iff
