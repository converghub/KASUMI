import ImpactActualHeat

/-! A cell is a spatial measure, for example Lebesgue measure restricted to
a cut polyhedron. The thermal budget excludes stored elastic energy. Kinetic
energy uses all three velocity components and is resolved per constituent. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled MeasureTheory Finset

structure Frame where
  ρ : Vec → ℝ
  v : Axis → Vec → ℝ
  U : Vec → ℝ

variable (f : Frame) (μ : Measure Vec)

def impulse (k : Axis) (p : Vec) := f.ρ p * f.v k p
def second (k : Axis) (p : Vec) := f.ρ p * f.v k p ^ 2
def massCell := ∫ p, f.ρ p ∂μ
def mean (k : Axis) := (∫ p, impulse f k p ∂μ) / massCell f μ
def thermalCell := ∫ p, f.U p ∂μ
def conserved (p : Vec) := f.U p + ∑ k, second f k p / 2
def energyCell := ∫ p, conserved f p ∂μ
def resolved := energyCell f μ - massCell f μ * (∑ k, mean f μ k ^ 2) / 2
def centered (k : Axis) (c : ℝ) (p : Vec) := f.ρ p * (f.v k p - c) ^ 2 / 2
def variance (k : Axis) := ∫ p, centered f k (mean f μ k) p ∂μ
def hidden := ∑ k, variance f μ k

structure Moments : Prop where
  density : Integrable f.ρ μ
  first : ∀ k, Integrable (impulse f k) μ
  square : ∀ k, Integrable (second f k) μ
  thermal : Integrable f.U μ
  positive : ∀ᵐ p ∂μ, 0 < f.ρ p

variable {f μ} {ν : Measure Vec}

theorem moments_mono (h : Moments f μ) (e : ν ≤ μ) : Moments f ν :=
  ⟨h.density.mono_measure e, fun k => (h.first k).mono_measure e,
    fun k => (h.square k).mono_measure e, h.thermal.mono_measure e,
    ae_mono e h.positive⟩

theorem mass_pos (h : Moments f μ) (hm : μ ≠ 0) : 0 < massCell f μ := by
  have hp : 0 ≤ᵐ[μ] f.ρ := h.positive.mono fun _ k => k.le
  refine (integral_nonneg_of_ae hp).lt_of_ne (fun e => ?_)
  have he := (integral_eq_zero_iff_of_nonneg_ae hp h.density).mp e.symm
  have : NeZero μ := ⟨hm⟩
  obtain ⟨p,hp,he⟩ := (h.positive.and he).exists
  exact hp.ne' he

theorem momentum_exact (h : Moments f μ) (k : Axis) :
    massCell f μ * mean f μ k = ∫ p, impulse f k p ∂μ := by
  by_cases hm : μ = 0
  · simp [hm,massCell]
  exact mul_div_cancel₀ _ (mass_pos h hm).ne'

theorem centered_poly (f : Frame) (k : Axis) (c : ℝ) :
    centered f k c =
      fun p => (second f k p - 2*c * impulse f k p + c^2 * f.ρ p) / 2 := by
  funext p
  unfold centered second impulse
  ring

theorem centered_integrable (h : Moments f μ) (k : Axis) (c : ℝ) :
    Integrable (centered f k c) μ := by
  rw [centered_poly]
  exact (((h.square k).sub ((h.first k).const_mul _)).add
    (h.density.const_mul _)).div_const _

theorem about (h : Moments f μ) (k : Axis) (c : ℝ) :
    (∫ p, centered f k c p ∂μ) =
      ((∫ p, second f k p ∂μ) - 2*c*(massCell f μ * mean f μ k)
        + c^2 * massCell f μ) / 2 := by
  have hs : Integrable (fun p => second f k p - 2*c * impulse f k p) μ :=
    (h.square k).sub ((h.first k).const_mul _)
  rw [centered_poly,integral_div,integral_add hs (h.density.const_mul _),
    integral_sub (h.square k) ((h.first k).const_mul _),integral_const_mul,
    integral_const_mul,momentum_exact h]
  rfl

theorem variance_formula (h : Moments f μ) (k : Axis) :
    variance f μ k = (∫ p, second f k p ∂μ) / 2 - massCell f μ * mean f μ k ^ 2 / 2 := by
  rw [variance,about h]
  ring

theorem parallel_axis (h : Moments f μ) (k : Axis) (c : ℝ) :
    (∫ p, centered f k c p ∂μ) =
      variance f μ k + massCell f μ * (mean f μ k - c)^2 / 2 := by
  rw [about h,variance_formula h]
  ring

theorem mass_nonneg (h : Moments f μ) : 0 ≤ massCell f μ :=
  integral_nonneg_of_ae (h.positive.mono fun _ k => k.le)

theorem variance_nonneg (h : Moments f μ) (k : Axis) : 0 ≤ variance f μ k :=
  integral_nonneg_of_ae (h.positive.mono fun _ a =>
    div_nonneg (mul_nonneg a.le (sq_nonneg _)) zero_le_two)

theorem hidden_nonneg (h : Moments f μ) : 0 ≤ hidden f μ :=
  sum_nonneg fun k _ => variance_nonneg h k

theorem variance_zero (h : Moments f μ) (k : Axis) :
    variance f μ k = 0 ↔ ∀ᵐ p ∂μ, f.v k p = mean f μ k := by
  have hp : 0 ≤ᵐ[μ] centered f k (mean f μ k) :=
    h.positive.mono fun _ a => div_nonneg (mul_nonneg a.le (sq_nonneg _)) zero_le_two
  rw [variance,integral_eq_zero_iff_of_nonneg_ae hp (centered_integrable h k _)]
  constructor
  · intro he
    filter_upwards [h.positive,he] with p hd he
    simpa [centered,hd.ne',sub_eq_zero] using he
  intro he
  filter_upwards [he] with p hv
  simp [centered,hv]

theorem hidden_zero (h : Moments f μ) :
    hidden f μ = 0 ↔ ∀ k, ∀ᵐ p ∂μ, f.v k p = mean f μ k := by
  rw [hidden,sum_eq_zero_iff_of_nonneg (fun k _ => variance_nonneg h k)]
  simp only [mem_univ,forall_const,variance_zero h]

theorem conserved_integrable (h : Moments f μ) : Integrable (conserved f) μ :=
  h.thermal.add (integrable_finset_sum _ fun k _ => (h.square k).div_const _)

theorem conservative_identity (h : Moments f μ) :
    resolved f μ - thermalCell f μ = hidden f μ := by
  unfold resolved energyCell conserved
  rw [integral_add h.thermal
    (integrable_finset_sum _ fun k _ => (h.square k).div_const _),
    integral_finset_sum _ (fun k _ => (h.square k).div_const _)]
  simp only [hidden,variance_formula h,sum_sub_distrib,thermalCell,integral_div,
    mul_sum,sum_div]
  ring

theorem oscillation_bound (h : Moments f μ) (k : Axis) (c r : ℝ)
    (hv : ∀ᵐ p ∂μ, |f.v k p - c| ≤ r) :
    variance f μ k ≤ massCell f μ * r^2 / 2 := by
  have ht : variance f μ k ≤ ∫ p, centered f k c p ∂μ := by
    rw [parallel_axis h]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (mass_nonneg h)
      (sq_nonneg _)) zero_le_two)
  refine ht.trans ?_
  rw [massCell,←integral_mul_const,←integral_div]
  apply integral_mono_ae (centered_integrable h k _) ((h.density.mul_const _).div_const _)
  filter_upwards [h.positive,hv] with p hp hvp
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (hvp.trans (le_abs_self _))) hp.le) zero_le_two

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.moments_mono
#print axioms Kasumi.Impact.Coarse.mass_pos
#print axioms Kasumi.Impact.Coarse.momentum_exact
#print axioms Kasumi.Impact.Coarse.centered_poly
#print axioms Kasumi.Impact.Coarse.centered_integrable
#print axioms Kasumi.Impact.Coarse.about
#print axioms Kasumi.Impact.Coarse.variance_formula
#print axioms Kasumi.Impact.Coarse.parallel_axis
#print axioms Kasumi.Impact.Coarse.mass_nonneg
#print axioms Kasumi.Impact.Coarse.variance_nonneg
#print axioms Kasumi.Impact.Coarse.hidden_nonneg
#print axioms Kasumi.Impact.Coarse.variance_zero
#print axioms Kasumi.Impact.Coarse.hidden_zero
#print axioms Kasumi.Impact.Coarse.conserved_integrable
#print axioms Kasumi.Impact.Coarse.conservative_identity
#print axioms Kasumi.Impact.Coarse.oscillation_bound
