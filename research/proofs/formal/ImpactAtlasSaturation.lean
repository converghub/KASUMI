import ImpactAtlasAlign

/-! Upper bound and saturation for each component measure. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ} {f w v : Space d → ℝ}

theorem nice_abs (h : Nice f) : Nice (fun x => |f x|) := by
  refine ⟨continuous_abs.measurable.comp h.meas,fun K hk => ?_⟩
  obtain ⟨M,hM⟩ := h.bound K hk
  exact ⟨M,fun x hx => by simpa only [Real.norm_eq_abs,abs_abs] using hM x hx⟩

theorem pair_bound (hf : Nice f) (hw : Nice w) (hc : HasCompactSupport w)
    (hv : ∀ y, |v y| ≤ w y) :
    |∫ y, f y * v y| ≤ ∫ y, |f y| * w y := by
  have hi : Integrable (fun y => |f y| * w y) volume :=
    ((nice_abs hf).mul hw).integrable hc.mul_left
  rw [←Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hv y) (abs_nonneg _)

theorem pair_limit (hf : Nice f) (hw : Nice w) (hc : HasCompactSupport w)
    {u : ℕ → Scalar} (hu : ∀ n, Mask (u n)) {p : Space d → X} (hp : Continuous p)
    (he : ∀ᵐ y ∂volume, w y ≠ 0 → Follows u (p y) (f y)) :
    Tendsto (fun n => ∫ y, f y * (u n (p y) * w y)) atTop
      (𝓝 (∫ y, |f y| * w y)) := by
  have hi : Integrable (fun x => f x * w x) volume :=
    (hf.mul hw).integrable hc.mul_left
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x * w x‖) ?_ hi.norm ?_ ?_
  · intro n
    exact (hf.meas.mul ((((hu n).smooth.continuous.comp hp).measurable).mul
      hw.meas)).aestronglyMeasurable
  · refine fun n => Eventually.of_forall fun y => ?_
    rw [mul_left_comm,norm_mul,Real.norm_eq_abs (u n _)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((hu n).bound _)
  filter_upwards [he] with x hx
  by_cases h : w x = 0
  · simp [h]
  apply tendsto_const_nhds.congr'
  filter_upwards [hx h] with n hn
  rw [←mul_assoc,hn]

theorem limit_volume {φ : Scalar} {b : Scalar} (hb : Nice b)
    (hp : Nice φ) (hc : HasCompactSupport φ)
    {u : ℕ → Scalar} (hu : ∀ n, Mask (u n)) (he : ∀ᵐ x ∂volume, φ x ≠ 0 → Follows u x (b x)) :
    Tendsto (fun n => volumeTerm b (u n * φ)) atTop
      (𝓝 (volumeTerm (fun x => |b x|) φ)) :=
  pair_limit hb hp hc hu continuous_id he

theorem limit_area (g : Graph) {φ : Scalar} {b : Vec → ℝ} (hb : Nice b)
    (hp : Nice φ) (hc : HasCompactSupport φ)
    {u : ℕ → Scalar} (hu : ∀ n, Mask (u n))
    (he : ∀ᵐ y ∂volume, φ (face g y) ≠ 0 → Follows u (face g y) (b y)) :
    Tendsto (fun n => area g b (u n * φ)) atTop
      (𝓝 (area g (fun y => |b y|) φ)) :=
  pair_limit hb (hp.comp (face_cont g)) (face_support g hc) hu (face_cont g) he

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.nice_abs
#print axioms Kasumi.Impact.Atlas.pair_bound
#print axioms Kasumi.Impact.Atlas.pair_limit
#print axioms Kasumi.Impact.Atlas.limit_volume
#print axioms Kasumi.Impact.Atlas.limit_area
