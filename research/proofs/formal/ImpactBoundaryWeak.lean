import ImpactBoundaryActual

/-! The tested caloric law with the time sections and all external
traces kept. Both strips use the same test at their common seam.
No condition is imposed on the exterior or on the endpoint tests. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S)

def timeSection (φ : Bool → Scalar) (t : ℝ) :=
  four fun b i => ∫ p, current d w b i (φ b) 0 (Coarse.embed t p) ∂Coarse.domain w

theorem physical_section (h : S.Oriented) {t : ℝ} (ht : t ∈ Set.Icc w.start w.finish)
    (b i : Bool) {ψ : Scalar} (hp : Continuous ψ) :
    Integrable (fun p => current d w b i ψ 0 (Coarse.embed t p)) (Coarse.domain w) ∧
    (∫ p, current d w b i ψ 0 (Coarse.embed t p) ∂Coarse.domain w) =
      (Coarse.row d w b i t).sectionAt .caloric ψ t := by
  have he := Coarse.section_integral (g := fun B z => ψ z * Coarse.densityAt .caloric B z)
    (Coarse.actual_good d w b i h ht) (fun _ _ hg => hp.continuousAt.mul (hg.2 .caloric))
  rw [Coarse.row_domain] at he
  simp only [current,test,Solution.streamFlux,Coarse.row_field]
  exact he

variable {φ : Bool → Scalar}

theorem section_first (h : S.Oriented) (hp : ∀ b, Continuous (φ b)) :
    timeSection d w φ w.start = sectionAt d .caloric φ (waiting w) w.start := by
  have ht : w.start ∈ Set.Icc w.start w.finish := ⟨le_rfl,(ordered_time w).le⟩
  simp only [timeSection,fun b i => (physical_section d w h ht b i (hp b)).2,
    Coarse.row,if_pos (w.early.trans S.time_pos).le,if_pos w.early.le,sectionAt]

theorem section_last (h : S.Oriented) (hp : ∀ b, Continuous (φ b)) :
    timeSection d w φ w.finish =
      if S.water.delta S.load < 0 then Release.terminal d w .caloric φ w.finish
      else sectionAt d .caloric φ (coupled w) w.finish := by
  have ht : w.finish ∈ Set.Icc w.start w.finish := ⟨(ordered_time w).le,le_rfl⟩
  simp only [timeSection,fun b i => (physical_section d w h ht b i (hp b)).2,
    Coarse.row,if_neg (not_le.mpr w.late),terminalRow]
  split <;> rfl

theorem measured (h : S.Oriented) (hp : ∀ r, ContDiff ℝ 1 (φ r)) (hc : Joined φ) :
    IntegrableOn (Solution.pairing d w φ .caloric) w.box volume ∧
    (∫ z in w.box, Solution.pairing d w φ .caloric z) +
        (actualWork d w φ + ∑ j, Solution.heating d w φ j) =
      timeSection d w φ w.finish - timeSection d w φ w.start + fluxTotal d w φ := by
  have ht : ∀ r, Continuous (φ r) := fun r => (hp r).continuous
  rw [actual_work_eq d w h hp,Solution.heating_eq,section_first d w h ht,section_last d w h ht,
    flux_total d w h ht,outward_eq]
  unfold Solution.pairing Solution.field
  split
  · rename_i hn
    have ha := Release.pairing_integral d w .caloric φ h hn hp
    refine ⟨ha.1,?_⟩
    change (∫ z in w.box, Release.pairing d w .caloric φ z) + _ = _
    rw [ha.2,Release.field_generated d w φ h hn ht]
    simpa only [Channel.weight,one_mul] using Release.interaction d w .caloric φ h hn hp hc
  rename_i hn
  have he := le_of_not_gt hn
  have ha := Film.pairing_integral d w .caloric φ h he hp
  refine ⟨ha.1,?_⟩
  change (∫ z in w.box, Film.pairing d w .caloric φ z) + _ = _
  rw [ha.2,Film.field_generated d w φ h he ht]
  simpa only [Channel.weight,one_mul] using Film.interaction d w .caloric φ h he hp hc

theorem measured_time (h : S.Oriented) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    let φ := Solution.timeTest f
    (∫ z in w.box, Solution.pairing d w φ .caloric z) +
        (weightedWork w f + ∑ j, Solution.heating d w φ j) =
      timeSection d w φ w.finish - timeSection d w φ w.start + weightedOutward d w f := by
  have hp (r : Bool) : ContDiff ℝ 1 (Solution.timeTest f r) :=
    hf.comp (contDiff_apply ℝ ℝ 0)
  have ht := (measured d w h hp (fun _ => rfl)).2
  rw [work_marginal d w h hf.continuous,flux_total d w h (fun r => (hp r).continuous),
    outward_marginal d w h hf.continuous] at ht
  exact ht

theorem actual_exterior (h : S.Oriented) :
    fluxTotal d w ones = exteriorTotal d w := by
  rw [flux_total d w h (φ := ones) (fun _ => continuous_const),←ledger_outward,
    ledger_exterior d w h]

theorem actual_work (h : S.Oriented) :
    actualWork d w ones = workTotal w := by
  rw [←ledger_actual d w h,ledger_work d w h]

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.physical_section
#print axioms Kasumi.Impact.Boundary.section_first
#print axioms Kasumi.Impact.Boundary.section_last
#print axioms Kasumi.Impact.Boundary.measured
#print axioms Kasumi.Impact.Boundary.measured_time
#print axioms Kasumi.Impact.Boundary.actual_exterior
#print axioms Kasumi.Impact.Boundary.actual_work
