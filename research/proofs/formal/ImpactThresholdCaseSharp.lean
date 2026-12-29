import ImpactThresholdCaseCircle
import ImpactThresholdCasePlain

/-! The hot branch has irrational bounds for all feasible rational settings.
Its width vanishes with an exact square-root law. The cold branch has the original width. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Quadratic Filter Set
open scoped Topology

variable {h q : ℝ}

def heats (h : ℝ) : Set ℝ :=
  {q | ∃ F, models h F ∧ dissipation A false true F = q}

def width (h : ℝ) := sSup (heats h) - sInf (heats h)

theorem heat_bounds (hh : 3 ≤ h) (hc : h < critical) :
    sInf (heats h) = 36+3*h/2-3*Real.sqrt (delta h) ∧
    sSup (heats h) = 36+3*h/2+3*Real.sqrt (delta h) := by
  have hp := Real.sqrt_pos.mpr ((delta_pos hh).mpr hc)
  have he : heats h =
      Ioo (36+3*h/2-3*Real.sqrt (delta h)) (36+3*h/2+3*Real.sqrt (delta h)) := by
    ext q
    exact (heat_iff hh).trans (and_iff_right hc)
  rw [he]
  exact ⟨csInf_Ioo (by linarith),csSup_Ioo (by linarith)⟩

theorem irrational_bounds (h : ℚ) (hh : 3 ≤ (h:ℝ)) (hm : ∃ F, models h F) :
    Irrational (sInf (heats h)) ∧ Irrational (sSup (heats h)) := by
  have hc := (models_exist hh).mp hm
  rw [(heat_bounds hh hc).1,(heat_bounds hh hc).2]
  exact heat_irrational h hh hc

theorem hot_three :
    heats 3 = Ioo (81/2-3*Real.sqrt 2) (81/2+3*Real.sqrt 2) := by
  ext q
  change (∃ F, models 3 F ∧ dissipation A false true F = q) ↔ _
  rw [heat_iff le_rfl,and_iff_right critical_gt]
  norm_num [delta]

theorem irrational_three :
    Irrational (81/2-3*Real.sqrt 2) ∧ Irrational (81/2+3*Real.sqrt 2) := by
  have hs := heat_irrational 3 (by norm_num) (by simpa using critical_gt)
  norm_num [delta] at hs
  exact hs

theorem cold_three :
    {q | ∃ F, BoundedLaw 1 F ∧ Reads A F ∧ tval F (pair 1 0) ≤ 3 ∧
      dissipation A false true F = q} = Ioo (49/2) (719/16) := by
  ext q
  exact cold_heat (by norm_num)

theorem width_eq (hh : 3 ≤ h) (hc : h < critical) :
    width h = 6*Real.sqrt (delta h) := by
  rw [width,(heat_bounds hh hc).1,(heat_bounds hh hc).2]
  ring

theorem width_limit :
    Tendsto (fun h => width h / Real.sqrt (critical-h)) (𝓝[<] critical)
      (𝓝 (6*Real.sqrt (Real.sqrt 57))) := by
  have ht : Continuous (fun h => 6*Real.sqrt (critical+h+1)) := by fun_prop
  have hs : Tendsto (fun h => 6*Real.sqrt (critical+h+1)) (𝓝[<] critical)
      (𝓝 (6*Real.sqrt (critical+critical+1))) := ht.continuousAt.continuousWithinAt
  rw [show critical+critical+1 = Real.sqrt 57 by unfold critical; ring] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds critical_gt)] with h hc hh
  have hl : h < critical := hc
  have hh' : 3 < h := hh
  have hp := Real.sqrt_pos.mpr (sub_pos.mpr hl)
  rw [width_eq hh'.le hl,delta_factor,Real.sqrt_mul (sub_nonneg.mpr hl.le),
    eq_div_iff hp.ne']
  ring

theorem comparison_risk (hh : 11/4 ≤ h) (r : ℝ) :
    (∃ y z : ℝ, ∀ F, BoundedLaw 1 F → Reads A F →
      |dissipation A false true F - (if tval F (pair 1 0) ≤ h then y else z)| ≤ r) ↔
      327/32 ≤ r := by
  constructor
  · rintro ⟨y,z,he⟩
    have hw : ∀ q ∈ Ioo (49/2:ℝ) (719/16), |q-y| ≤ r := by
      intro q hq
      obtain ⟨F,hf,hr,ht,rfl⟩ := (cold_heat hh).mpr hq
      simpa [ht] using he F hf hr
    have hs := (Interface.Germ.open_minimax (by norm_num : (49/2:ℝ) < 719/16) y r).mp hw
    linarith [abs_nonneg (y-((49/2+719/16)/2))]
  intro hr
  refine ⟨1111/32,1111/32,fun F hf ha => ?_⟩
  have hq := plain_heat.mp ⟨F,hf,ha,rfl⟩
  rw [ite_self,abs_le]
  exact ⟨by linarith [hq.1],by linarith [hq.2]⟩

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.heat_bounds
#print axioms Kasumi.Impact.Envelope.Thermometer.irrational_bounds
#print axioms Kasumi.Impact.Envelope.Thermometer.hot_three
#print axioms Kasumi.Impact.Envelope.Thermometer.irrational_three
#print axioms Kasumi.Impact.Envelope.Thermometer.cold_three
#print axioms Kasumi.Impact.Envelope.Thermometer.width_eq
#print axioms Kasumi.Impact.Envelope.Thermometer.width_limit
#print axioms Kasumi.Impact.Envelope.Thermometer.comparison_risk
