import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology

/-! Strict feasibility for two positive prices. Adding the three positive
coordinate directions forces all three entries of the separating functional
to be positive. Its third entry then normalizes the coefficient of the cost. -/

namespace Kasumi.Impact.Envelope
open Finset

variable {ι : Type*} [Fintype ι]

/-- A finite family admitting no normalized nonnegative dependence lies
strictly on one side of a hyperplane through the origin. -/
theorem separate_rows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∑ i, w i • v i) ≠ 0) :
    ∃ f : E →L[ℝ] ℝ, ∀ i, 0 < f (v i) := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] E :=
    ∑ i, (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight (v i)
  have hL (w) : L w = ∑ i, w i • v i := by
    simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  have hz : (0 : E) ∉ L '' stdSimplex ℝ ι := by
    rintro ⟨w, hw, he⟩
    exact h w hw.1 hw.2 ((hL w).symm.trans he)
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
    ((convex_stdSimplex ℝ ι).linear_image L)
    ((isCompact_stdSimplex ι).image L.continuous_on_pi).isClosed hz
  rw [map_zero] at hu
  refine ⟨f, fun i => hu.trans (hf _ ?_)⟩
  exact ⟨_, ite_eq_mem_stdSimplex ℝ i, by simp [hL, ite_smul]⟩

/-- The test on probability weights also tests every nonzero nonnegative
combination, after dividing by its total mass. -/
theorem dual_rescale (a b c : ι → ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ i, w i * a i) ≤ 0 → (∑ i, w i * b i) ≤ 0 → 0 < ∑ i, w i * c i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i)
    (ha : (∑ i, w i * a i) ≤ 0) (hb : (∑ i, w i * b i) ≤ 0) :
    0 < ∑ i, w i * c i := by
  let r := (∑ i, w i)⁻¹
  have hr : 0 < r := inv_pos.mpr hm
  have he (x : ι → ℝ) : (∑ i, r * w i * x i) = r * ∑ i, w i * x i := by
    simp only [mul_assoc, mul_sum]
  have hc := h (fun i => r * w i) (fun i => mul_nonneg hr.le (hw i))
    (by rw [← mul_sum]; exact inv_mul_cancel₀ hm.ne')
    (by rw [he]; exact mul_nonpos_of_nonneg_of_nonpos hr.le ha)
    (by rw [he]; exact mul_nonpos_of_nonneg_of_nonpos hr.le hb)
  rw [he] at hc
  exact pos_of_mul_pos_right hc hr.le

omit [Fintype ι] in
/-- A strictly positive functional on the rows and on each coordinate
direction gives two strictly positive coefficients. -/
theorem dual_normalize (a b c : ι → ℝ) (f : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
    (hx : 0 < f (1, 0, 0)) (hy : 0 < f (0, 1, 0)) (hz : 0 < f (0, 0, 1))
    (hf : ∀ i, 0 < f (a i, b i, c i)) :
    ∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i + P * a i + T * b i := by
  refine ⟨_, _, div_pos hx hz, div_pos hy hz, fun i => ?_⟩
  have hv : (a i, b i, c i) = a i • ((1, 0, 0) : ℝ × ℝ × ℝ) +
      b i • ((0, 1, 0) : ℝ × ℝ × ℝ) + c i • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  have hi := div_pos (hf i) hz
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul] at hi
  simp only [smul_eq_mul, add_div, mul_div_assoc, div_self hz.ne', mul_one] at hi
  linarith only [hi]

/-- A normalized dependence on the rows and the three coordinate directions
would violate the test on cost. -/
theorem dual_obstruction (a b c : ι → ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ i, w i * a i) ≤ 0 → (∑ i, w i * b i) ≤ 0 → 0 < ∑ i, w i * c i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : (∑ i, w i) + (x + y + z) = 1) :
    (∑ i, w i • (a i, b i, c i)) + (x, y, z) ≠ 0 := by
  intro he
  have ha : (∑ i, w i * a i) + x = 0 := by
    simpa [Prod.fst_sum] using congrArg Prod.fst he
  have hb : (∑ i, w i * b i) + y = 0 := by
    simpa [Prod.fst_sum, Prod.snd_sum] using congrArg (fun u => u.2.1) he
  have hc : (∑ i, w i * c i) + z = 0 := by
    simpa [Prod.snd_sum] using congrArg (fun u => u.2.2) he
  rcases (sum_nonneg (s := univ) (fun i _ => hw i)).eq_or_lt with heq | hpos
  · have hw0 := (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp heq.symm
    have hw' (i) := hw0 i (mem_univ i)
    simp only [hw', zero_mul, sum_const_zero, zero_add] at ha hb hc hm
    linarith only [ha, hb, hc, hm]
  have hp := dual_rescale a b c h w hw hpos (by linarith only [hx, ha])
    (by linarith only [hy, hb])
  linarith only [hp, hc, hz]

/-- Exact alternative for a finite family of strict affine inequalities
on the open positive quadrant. The index type may be empty. -/
theorem positive_dual (a b c : ι → ℝ) :
    (∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i + P * a i + T * b i) ↔
    (∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ i, w i * a i) ≤ 0 → (∑ i, w i * b i) ≤ 0 → 0 < ∑ i, w i * c i) := by
  constructor
  · rintro ⟨P, T, hP, hT, hf⟩ w hw hm ha hb
    obtain ⟨i, hi, hwi⟩ := exists_ne_zero_of_sum_ne_zero (hm ▸ one_ne_zero : (∑ i, w i) ≠ 0)
    have hp : 0 < ∑ i, w i * (c i + P * a i + T * b i) :=
      sum_pos' (fun j _ => mul_nonneg (hw j) (hf j).le)
        ⟨i, hi, mul_pos ((hw i).lt_of_ne hwi.symm) (hf i)⟩
    simp only [mul_add, mul_left_comm (w _) P, mul_left_comm (w _) T,
      sum_add_distrib, ← mul_sum] at hp
    linarith only [hp, mul_nonpos_of_nonneg_of_nonpos hP.le ha,
      mul_nonpos_of_nonneg_of_nonpos hT.le hb]
  · intro h
    let v : ι ⊕ Fin 3 → ℝ × ℝ × ℝ :=
      Sum.elim (fun i => (a i, b i, c i)) ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    have hn (w : ι ⊕ Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : (∑ i, w i) = 1) :
        (∑ i, w i • v i) ≠ 0 := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_three] at hm ⊢
      simpa [v, Prod.mk_add_mk] using dual_obstruction a b c h (fun i => w (.inl i))
        (fun i => hw (.inl i)) (hw (.inr 0)) (hw (.inr 1)) (hw (.inr 2)) hm
    obtain ⟨f, hf⟩ := separate_rows v hn
    exact dual_normalize a b c f (hf (.inr 0)) (hf (.inr 1)) (hf (.inr 2))
      (fun i => hf (.inl i))

end Kasumi.Impact.Envelope

#print axioms Kasumi.Impact.Envelope.separate_rows
#print axioms Kasumi.Impact.Envelope.dual_rescale
#print axioms Kasumi.Impact.Envelope.dual_normalize
#print axioms Kasumi.Impact.Envelope.dual_obstruction
#print axioms Kasumi.Impact.Envelope.positive_dual
