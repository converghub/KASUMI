import ImpactDiffuseFrontShearCampaign

/-!
Exact replay of an adaptive campaign. Matching the readings in the focal experiment suffices
as soon as all other visited shock strengths keep their constitutive profiles. This argument
refers only to the nominal path of the adaptive campaign.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

variable {w : Medium} (D : Regime) (T : Campaign w) (G : Plane → ℝ)

theorem result_match :
    result T G = result T (nominal w) ↔
      (∀ R ∈ trials T, value R G = value R (nominal w)) ∧
      ∀ p ∈ sites T, G =ᶠ[𝓝 p] nominal w := by
  induction T with
  | stop => simp [result,trials,sites]
  | inspect p k ih =>
    rw [result,result,List.cons.injEq,Sum.inr.injEq,Sigma.mk.injEq,heq_eq_eq,trials,sites]
    by_cases he : (G : GermAt p) = nominal w
    · rw [he,ih]
      simp [Filter.Germ.coe_eq.mp he]
    simp [Filter.Germ.coe_eq.not.mp he]
  | launch R k ih =>
    rw [result,result,List.cons.injEq,Sum.inl.injEq,trials,sites]
    by_cases he : value R G = value R (nominal w)
    · rw [he,ih]
      simp [he]
    simp [he]

theorem focus_match (hw : D.toMedium = w) :
    (∀ s ∈ windows (focus D T), display s G = display s (nominal w)) ↔
      ∀ R ∈ trials T, D.mach = R.regime.mach → value R G = value R (nominal w) := by
  have he : (DiffuseFront.experiment D).F = nominal w := nominal_eq D hw
  induction T with
  | stop => simp [trials,focus,windows]
  | inspect p k ih => rw [focus,windows,he,trials]; exact ih _
  | launch R k ih =>
    rw [focus,trials]
    by_cases hm : D.mach = R.regime.mach
    · rw [if_pos hm,windows,focus_value D R hw hm,List.forall_mem_cons,
        List.forall_mem_cons,translate_display D _ _ _ (hw.trans R.material.symm) hm,
        translate_display D _ _ _ (hw.trans R.material.symm) hm]
      refine and_congr ?_ (ih _)
      simp only [value,hm,true_implies]
    rw [if_neg hm,List.forall_mem_cons]
    simp only [hm,false_implies,true_and]
    exact ih _

theorem replay_focal (hw : D.toMedium = w) :
    logbook (focus D T) G = logbook (focus D T) (nominal w) ↔
      (∀ R ∈ trials T, D.mach = R.regime.mach → value R G = value R (nominal w)) ∧
      ∀ p ∈ sites T, G =ᶠ[𝓝 p] nominal w := by
  have h := replies_match (focus D T) G
  rw [show (DiffuseFront.experiment D).F = nominal w from nominal_eq D hw,
    focus_sites D T hw,focus_match D T G hw] at h
  exact h

theorem preserved_trial (R : Trial w) (hg : Common w G)
    (hp : DiffuseFront.profile R.regime.r⁻¹ G = DiffuseFront.profile R.regime.r⁻¹ (nominal w)) :
    value R G = value R (nominal w) := by
  rw [←nominal_eq R.regime R.material] at hp ⊢
  have hs := (hg R.regime R.material R.waves).unsheared.accounts.1.1
  have he (i : Bool) : Calorimetry.shock (experiment R.regime R.waves) G (R.sensor i).φ =
      Calorimetry.shock (experiment R.regime R.waves) (energy R.regime) (R.sensor i).φ := by
    rw [heat_same,heat_same]
    exact (profile_windows R.regime hs hp (erase _ _ (R.sensor i))).1
  rw [value,value,display,display,he,he]

theorem replay (hw : D.toMedium = w) (hg : Common w G)
    (hp : ∀ R ∈ trials T, D.mach ≠ R.regime.mach →
      DiffuseFront.profile R.regime.r⁻¹ G = DiffuseFront.profile R.regime.r⁻¹ (nominal w)) :
    result T G = result T (nominal w) ↔
      logbook (focus D T) G = logbook (focus D T) (nominal w) := by
  rw [result_match,replay_focal D T G hw]
  refine and_congr ?_ Iff.rfl
  constructor
  · exact fun h R hr _ => h R hr
  intro h R hr
  by_cases hm : D.mach = R.regime.mach
  · exact h R hr hm
  exact preserved_trial G R hg (hp R hr hm)

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.result_match
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.focus_match
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.replay_focal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.preserved_trial
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.replay
