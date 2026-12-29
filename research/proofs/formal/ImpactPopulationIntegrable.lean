import ImpactPopulationAffordable
import ImpactPopulationAllocation

/-! The correction is integrable on every nonnegative sensor when the corresponding total physical shock load is finite. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {p : Mesh I} {A : Set X}
variable {J : Loads I} {C : Face I → I → Site}
variable {S : Set Plane} {t : ℝ} {F G H : Plane → ℝ}
variable {φ : Scalar}

variable {hf : Envelope.Stable F}

theorem finance (hl : Labelled S hf J C p A) (ht : traceable C p)
    (hp : Window φ) (hs : Function.support φ ⊆ A) (hu : charged (front J) p φ) :
    Integrable (positive.indicator (ceiling S F - F)) (population C p φ) := by
  induction p generalizing A φ with
  | leaf =>
    rw [population]
    exact integrable_zero_measure
  | split g l r il ir =>
    rw [Labelled,OnEdges] at hl
    rw [population]
    refine ((il hl.1 ht.1 (restrict_window hp g (-1)) (inside hs) hu.1).add_measure
      (ir hl.2.1 ht.2.1 (restrict_window hp g 1) (inside hs) hu.2.1)).add_measure ?_
    rw [captured,integrable_finset_sum_measure]
    intro i _
    obtain ⟨_,hd,hn,hm⟩ := carriers ht hp i
    have hg := measurable_debit hf S
    apply purchase hd hn hm hg
    apply hu.2.2.mono' (hd.mul (hg.comp hm)).aestronglyMeasurable
    filter_upwards [hl.2.2] with y hy
    by_cases he : face g y ∈ A
    · have hb := dominant (hy he i)
      have hi := Finset.single_le_sum (f := fun j => (J (meet g l r y) j).shock)
        (fun j _ => (joint_transfer (read_physical (hy he j)).1).2.1) (Finset.mem_univ i)
      rw [carrierMass,mul_right_comm,Real.norm_eq_abs]
      exact (abs_of_nonneg (mul_nonneg hb.1 (hp.nonneg _))).le.trans
        (mul_le_mul_of_nonneg_right (hb.2.trans hi) (hp.nonneg _))
    simp only [carrierMass,if_outside hs he,mul_zero,zero_mul,norm_zero,le_refl]

variable {E : Experiment I}

theorem base_correction (s : Sensor E) :
    IntegrableOn (ceiling E.S E.F - E.F) positive (recorded E s.φ) :=
  (integrable_indicator_iff positive_open.measurableSet).mp
    (finance E.physical E.trace (sensing s) s.scope (paid E.regular.front (sensing s)))

theorem common_ceiling (h : law E G) : ceiling E.S G = ceiling E.S E.F :=
  ceiling_data fun _ hx => close_gap E.energy h hx.1 hx.2

theorem charged_iff (h : law E G) :
    observable E G ↔ ∀ s : Sensor E, charged (front (loads E G)) E.p s.φ := by
  constructor
  · intro hh s
    rw [loads,shock_source]
    exact affordable (paid E.regular.front (sensing s)) E.trace (sensing s)
      ((hh.2 s).integrable_indicator positive_open.measurableSet) (-1)
  intro hh
  refine ⟨h,fun s => ?_⟩
  have ha := (integrable_indicator_iff positive_open.measurableSet).mp
    (finance (governing h).2.2.2 E.trace (sensing s) s.scope (hh s))
  rw [common_ceiling h] at ha
  simpa only [sub_sub_sub_cancel_left] using (base_correction s).sub ha

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.finance
#print axioms Kasumi.Impact.Atlas.Calorimetry.base_correction
#print axioms Kasumi.Impact.Atlas.Calorimetry.common_ceiling
#print axioms Kasumi.Impact.Atlas.Calorimetry.charged_iff
