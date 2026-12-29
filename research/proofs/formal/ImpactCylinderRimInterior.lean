import ImpactCylinderRimDefect

/-! Pass from compact tests to the open cell indicator. The approximation
vanishes on the boundary itself, including traces carried by that boundary. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Control
open scoped Topology

variable {u : ℕ → Scalar} {ws : List Wall}

theorem interior_limit {d : ℕ} {f w : Space d → ℝ} (hf : Nice f) (hw : Nice w)
    (hc : HasCompactSupport w) (hu : ∀ n, Mask (u n)) {p : Space d → X}
    (hp : Continuous p) (he : ∀ y, w y ≠ 0 → ∀ᶠ n in atTop, u n (p y) = 1) :
    Tendsto (fun n => ∫ y, f y * (u n (p y) * w y)) atTop (𝓝 (∫ y, f y * w y)) := by
  have hi : Integrable (fun x => f x * w x) volume :=
    (hf.mul hw).integrable hc.mul_left
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x * w x‖) ?_ hi.norm ?_ ?_
  · intro n
    exact (hf.meas.mul ((((hu n).smooth.continuous.comp hp).measurable).mul
      hw.meas)).aestronglyMeasurable
  · refine fun n => Eventually.of_forall fun y => ?_
    rw [mul_left_comm,norm_mul,Real.norm_eq_abs (u n _)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((hu n).bound _)
  refine Eventually.of_forall fun x => ?_
  by_cases h : w x = 0
  · simp [h]
  apply tendsto_const_nhds.congr'
  filter_upwards [he x h] with n hn
  rw [hn,one_mul]

theorem interior_accounts {α : Type} {p : Patch α} {V : α → Scalar} {F : Edge α → ℝ}
    (hv : Every (fun a => Nice (V a)) p) (hf : RegularFaces F p)
    {φ : Scalar} (hp : Nice φ) (hc : HasCompactSupport φ)
    (hu : ∀ n, Mask (u n)) (he : ∀ x, φ x ≠ 0 → ∀ᶠ n in atTop, u n x = 1) :
    Tendsto (fun n => account V F p (u n * φ)) atTop (𝓝 (account V F p φ)) := by
  induction p generalizing φ with
  | leaf a => exact interior_limit (f := V a) hv hp hc hu continuous_id he
  | split g l r hl hr =>
    rw [Every] at hv
    rw [RegularFaces] at hf
    have hh (s : ℝ) (x : X) (h : (side g s).indicator φ x ≠ 0) : ∀ᶠ n in atTop, u n x = 1 :=
      he x (fun hx => h (by simp [indicator_apply,hx]))
    have e (s : ℝ) (n : ℕ) : (side g s).indicator (u n * φ) =
        u n * (side g s).indicator φ := by
      funext x
      by_cases h : x ∈ side g s <;> simp [h]
    simp only [account,splice,e]
    exact ((hl hv.1 hf.1 (hp.restrict (side_open g _).measurableSet)
      (support_indicator hc _) (hh _)).add (hr hv.2 hf.2.1
        (hp.restrict (side_open g _).measurableSet) (support_indicator hc _) (hh _))).add
      (interior_limit hf.2.2 (hp.comp (face_cont g)) (face_support g hc) hu
        (face_cont g) (fun y => he _))

theorem cell_tests (hk : IsCompact (closure (cell ws))) :
    ∃ u : ℕ → Scalar, (∀ n, Mask (u n) ∧ Test (u n) ∧ tsupport (u n) ⊆ cell ws) ∧
      (∀ x ∈ cell ws, ∀ᶠ n in atTop, u n x = 1) ∧
      ∀ n, u n * Control.unit ws = u n := by
  obtain ⟨w,hw,he⟩ := local_sequence (cell_open ws)
  refine ⟨w,fun n => ⟨(hw n).1,⟨(hw n).1.smooth,?_⟩,(hw n).2⟩,he,?_⟩
  · exact hk.of_isClosed_subset (isClosed_tsupport _) ((hw n).2.trans subset_closure)
  intro n
  funext x
  by_cases hx : x ∈ cell ws
  · simp [Control.unit,hx]
  have hz : w n x = 0 := not_not.mp fun h => hx ((hw n).2 ((subset_tsupport _) h))
  simp [hz]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.interior_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.interior_accounts
#print axioms Kasumi.Impact.Atlas.Cylinder.cell_tests
