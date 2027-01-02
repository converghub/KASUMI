import medium_gc_global

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A lower volume ratio suffices. Expansion costs at most the original pressure term. -/
theorem guard_pressure {δ J p : ℝ} (hd : 0 < δ) (hj : δ ≤ J) (hp : 0 < p) :
    p * ((J - 1)^4 / J^3) ≤ max 1 (1 / δ^2) * (p / J + p * J) := by
  have h := hd.trans_le hj
  rcases le_total 1 J with hJ | hJ
  · calc
      _ ≤ p * (J^4 / J^3) := by
        gcongr
        · exact sub_nonneg.mpr hJ
        · exact sub_le_self _ zero_le_one
      _ = 1 * (p * J) := by field_simp; ring
      _ ≤ _ := mul_le_mul (le_max_left ..) (le_add_of_nonneg_left (by positivity))
        (by positivity) (by positivity)
  · have h4 : (J - 1)^4 ≤ 1 := by
      rw [← (show Even (4:ℕ) by decide).neg_pow, neg_sub]
      exact pow_le_one₀ (sub_nonneg.mpr hJ) (sub_le_self _ h.le)
    calc
      _ ≤ p * (1 / J^3) := by gcongr
      _ = 1 / J^2 * (p / J) := by field_simp; left; ring
      _ ≤ _ := mul_le_mul ((one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hd.le hj 2)).trans (le_max_right ..))
        (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)

theorem guard_stored (L : Kernel H) (b : Body) {q : H} {δ : ℝ} (hd : 0 < δ)
    (hf : ∀ p ∈ b.region, δ ≤ vol L q p) :
    b.pressure * guard L b q ≤ max 1 (1 / δ^2) * stored L b q := by
  have hq : q ∈ Good L b.region := fun p hp => hd.trans_le (hf p hp)
  have hi : Integrable (density L 0 b.pressure q) b.vol := by
    apply ContinuousOn.integrableOn_compact b.compact
    intro x hx
    exact ((smooth_density (L := L) (z := (q,x)) 0 b.pressure (hq x hx)).continuousAt.comp
      (show ContinuousAt (fun z => (q,z)) x from
        (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have hs : 0 ≤ ∫ x, density L 1 0 q x ∂b.shear :=
    integral_nonneg_of_ae (b.shear_inside.mono fun x hx =>
      density_nonnegative 1 0 zero_le_one le_rfl (hq x hx))
  unfold stored guard
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) (by positivity))
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae ((guard_integrable L b hq).const_mul _) (hi.const_mul _)
    (b.vol_inside.mono fun x hx => ?_)
  simpa only [density, quartic, zero_mul, zero_add, Sweep.root_cube] using
    (guard_pressure hd (hf x hx) b.positive :
      b.pressure * ((vol L q x - 1)^4 / vol L q x^3) ≤
        max 1 (1 / δ^2) * (b.pressure / vol L q x + b.pressure * vol L q x))

variable [CompleteSpace H]

theorem stored_allowance {S : System H} (P : Potential S) {q v : H}
    (hq : q ∈ Good S.L S.b.region) {T t r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1)
    {x : ℝ → State H} (hx : Motion P r q v T x) (ht : t ∈ Icc 0 T) :
    stored S.L S.b (x t).1 ≤ allowance P 1 q v T := by
  obtain ⟨hl,hs,hrev⟩ := nonnegative hx ht
  have hh : 0 ≤ heat (x t).2.2 := add_nonneg (Finset.sum_nonneg (fun i _ => hl i)) hs
  have ha := mul_nonneg hr.1.le (P.nonneg (hx.2 t ht).1)
  have hk := (mul_nonneg S.inertia.pos.le (sq_nonneg ‖(x t).2.1‖)).trans
    (positive_form S.inertia (x t).2.1)
  have hw := (work_limit hx ht).trans (mul_le_mul_of_nonneg_right ht.2 S.inlet.cap_nonneg)
  have he := balance_const hx ht
  have hq' : r * P.value (start q v).1 ≤ 1 * P.value (start q v).1 :=
    mul_le_mul_of_nonneg_right hr.2 (P.nonneg hq)
  unfold balance total energy at he
  unfold allowance total energy
  linarith only [hk,hh,hrev,hw,he,ha,hq']

theorem floor_bound (S : System H) (q v : H) (hq : q ∈ Good S.L S.b.region) (T : ℝ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℝ, ∀ r ∈ Ioc (0:ℝ) 1, ∀ x, Motion (bulk S) r q v T x →
      ∀ t ∈ Icc 0 T, (∀ p ∈ S.b.region, δ ≤ vol S.L (x t).1 p) →
        guard S.L S.b (x t).1 ≤ M := by
  refine ⟨max 1 (1 / δ^2) * allowance (bulk S) 1 q v T / S.b.pressure,?_⟩
  intro r hr x hx t ht hf
  apply (le_div_iff₀ S.b.positive).mpr
  rw [mul_comm]
  exact (guard_stored S.L S.b hd hf).trans
    (mul_le_mul_of_nonneg_left (stored_allowance (bulk S) hq hr hx ht) (by positivity))

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.guard_pressure
#print axioms Kasumi.FreeBoundary.Medium.Global.guard_stored
#print axioms Kasumi.FreeBoundary.Medium.Global.stored_allowance
#print axioms Kasumi.FreeBoundary.Medium.Global.floor_bound
