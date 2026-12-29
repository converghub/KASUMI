import ImpactCoarseEstimate

/-! Pooling two nonuniform cells gives their internal variances plus the
reduced-mass energy of their mean velocity difference. The identity also
covers empty children. It is independent of the thermodynamic closure. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory

def pooled (a b u v : ℝ) := a * b / (a+b) * (u-v)^2 / 2

theorem pooled_positive {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < pooled a b u v ↔ u ≠ v := by
  constructor
  · rintro h rfl
    simp [pooled] at h
  intro h
  exact half_pos (mul_pos (div_pos (mul_pos ha hb) (add_pos ha hb))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

theorem two_means {a b u v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (a+b)*w = a*u+b*v) :
    a*(u-w)^2/2 + b*(v-w)^2/2 = pooled a b u v := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · obtain ⟨rfl,rfl⟩ := (add_eq_zero_iff_of_nonneg ha hb).mp h.symm
    simp [pooled]
  rw [show w = (a*u+b*v)/(a+b) from
    (eq_div_iff h.ne').mpr ((mul_comm _ _).trans he)]
  unfold pooled
  field_simp
  ring

variable {μ ν : Measure Vec} {f : Frame} {k : Axis}

theorem pair_mass (h : Moments f (μ+ν)) :
    massCell f (μ+ν) = massCell f μ + massCell f ν := by
  obtain ⟨ha,hb⟩ := integrable_add_measure.mp h.density
  exact integral_add_measure ha hb

theorem pair_momentum (h : Moments f (μ+ν)) (k : Axis) :
    (massCell f μ + massCell f ν) * mean f (μ+ν) k =
      massCell f μ * mean f μ k + massCell f ν * mean f ν k := by
  obtain ⟨ha,hb⟩ := integrable_add_measure.mp (h.first k)
  rw [←pair_mass h,momentum_exact h,integral_add_measure ha hb,
    momentum_exact (moments_mono h (Measure.le_add_right le_rfl)),
    momentum_exact (moments_mono h (Measure.le_add_left le_rfl))]

theorem pair_variance (h : Moments f (μ+ν)) (k : Axis) :
    variance f (μ+ν) k =
      variance f μ k + variance f ν k +
        pooled (massCell f μ) (massCell f ν) (mean f μ k) (mean f ν k) := by
  have hl := moments_mono h (Measure.le_add_right (ν' := ν) le_rfl)
  have hr := moments_mono h (Measure.le_add_left (ν' := μ) le_rfl)
  obtain ⟨ha,hb⟩ := integrable_add_measure.mp (centered_integrable h k (mean f (μ+ν) k))
  have he := two_means (mass_nonneg hl) (mass_nonneg hr) (pair_momentum h k)
  conv_lhs => rw [variance,integral_add_measure ha hb,parallel_axis hl,parallel_axis hr]
  rw [←he]
  ring

theorem constant_mass {a : ℝ} (he : ∀ᵐ p ∂μ, f.ρ p = a) :
    massCell f μ = a * μ.real Set.univ := by
  have hh : f.ρ =ᵐ[μ] (fun _ => a) := he
  rw [massCell,integral_congr_ae hh,integral_const,smul_eq_mul,mul_comm]

theorem constant_mean {v : ℝ} (he : ∀ᵐ p ∂μ, f.v k p = v) (hm : 0 < massCell f μ) :
    mean f μ k = v := by
  have hh : impulse f k =ᵐ[μ] fun p => f.ρ p * v := by
    filter_upwards [he] with p hp
    rw [impulse,hp]
  rw [mean,integral_congr_ae hh,integral_mul_const]
  exact mul_div_cancel_left₀ _ hm.ne'

theorem collapse_axis {v : ℝ} (h : Moments f μ) (hv : ∀ᵐ p ∂μ, f.v 0 p = v)
    (hz : ∀ᵐ p ∂μ, f.v 1 p = 0) : hidden f μ = variance f μ 2 := by
  rw [hidden,Fin.sum_univ_three,one_velocity h 0 v hv,one_velocity h 1 0 hz,zero_add,zero_add]

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.pooled_positive
#print axioms Kasumi.Impact.Coarse.two_means
#print axioms Kasumi.Impact.Coarse.pair_mass
#print axioms Kasumi.Impact.Coarse.pair_momentum
#print axioms Kasumi.Impact.Coarse.pair_variance
#print axioms Kasumi.Impact.Coarse.constant_mass
#print axioms Kasumi.Impact.Coarse.constant_mean
#print axioms Kasumi.Impact.Coarse.collapse_axis
