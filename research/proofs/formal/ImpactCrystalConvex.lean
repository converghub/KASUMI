import Mathlib.Analysis.Calculus.Deriv.MeanValue
import ImpactCrystalEnergy

/-! Strict convexity for uniaxial deformations with variable entropy.
Both the thermal pressure and the full normal compression are positive.
No smallness condition is imposed on the shock itself. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def Stable (A : Crystal) (u : Caloric) (d : ℝ) : Prop :=
  ∀ τ s, Strip A d τ s →
    0 < τ ∧ A.p/2 ≤ -deriv (fun y => u.U y s) τ ∧ A.p/2 ≤ pressure A u τ s ∧
    ∃ T C M, Gibbs A u τ s T C M ∧ 0 < T ∧ A.K/2 ≤ C ∧
      A.K/2*T ≤ C*T - M^2 ∧ ∀ a c, a ≠ 0 ∨ c ≠ 0 →
        0 < deriv (deriv (along (energy A u) τ s a c)) 0

variable (A : Crystal) {d τ s z : ℝ}

theorem schur_margin (hd : 0 < d) (hz : |z| ≤ window A d) (hs : Strip A d τ s) :
    A.K/2 ≤ schur A d z τ s := by
  have hb := A.stiffening
  have h : 0 ≤ 3 * A.B * (1-τ)^2 := by positivity
  unfold schur
  linarith only [h,(abs_le.mp (margins A hd hz hs).2).1]

theorem quadratic (d z τ s a c : ℝ) :
    stiffness A d z τ s * a^2 + 2 * coupling d z τ s * a * c + theta d z τ s * c^2 =
      schur A d z τ s * a^2 + theta d z τ s * (c + shiftSlope d z τ * a)^2 := by
  unfold stiffness coupling
  ring

theorem positive_definite (hd : 0 < d) (hz : |z| ≤ window A d)
    (hs : Strip A d τ s) {a c : ℝ} (hne : a ≠ 0 ∨ c ≠ 0) :
    0 < stiffness A d z τ s * a^2 + 2 * coupling d z τ s * a * c +
      theta d z τ s * c^2 := by
  have ht := (theta_bounds A hd hz hs).1
  have hk := (half_pos A.bulk).trans_le (schur_margin A hd hz hs)
  rw [quadratic]
  by_cases ha : a = 0
  · have hc := hne.resolve_left (not_not.mpr ha)
    simp only [ha,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact mul_pos ht (sq_pos_of_ne_zero hc)
  exact add_pos_of_pos_of_nonneg (mul_pos hk (sq_pos_of_ne_zero ha))
    (mul_nonneg ht.le (sq_nonneg _))

theorem stable (hd : 0 < d) (hu : d < 1) (hz : |z| ≤ window A d) :
    Stable A (modified A d z) d := by
  intro τ s hs
  have hp := (abs_le.mp (margins A hd hz hs).1).2
  have ht := (theta_bounds A hd hz hs).1
  have hk := schur_margin A hd hz hs
  refine ⟨(sub_pos.mpr hu).trans_le hs.1,?_,?_,_,_,_,gibbs A d z τ s,ht,?_,?_,fun a c h => ?_⟩
  · rw [(volume_deriv A d z τ s).deriv]
    unfold theta at hp
    linarith only [hp]
  · have hτ := sub_nonneg.mpr hs.2.1
    have hK := A.bulk
    have hB := A.stiffening
    have hw : 0 ≤ A.K * (1-τ) + A.B * (1-τ)^3 := by positivity
    rw [pressure_formula,load]
    linarith only [hp,hw]
  · exact hk.trans (le_add_of_nonneg_right (mul_nonneg ht.le (sq_nonneg _)))
  · unfold stiffness coupling
    linear_combination mul_le_mul_of_nonneg_right hk ht.le
  rw [((gibbs A d z τ s).second a c).deriv]
  exact positive_definite A hd hz hs h

theorem segment_in_strip {τ' s' t : ℝ} (h : Strip A d τ s) (h' : Strip A d τ' s')
    (ht : t ∈ Set.Icc (0:ℝ) 1) : Strip A d (τ+t*(τ'-τ)) (s+t*(s'-s)) := by
  have hp := ht.1
  have hn := sub_nonneg.mpr ht.2
  refine ⟨?_,?_,?_⟩
  · linear_combination (1-t) * h.1 + t * h'.1
  · linear_combination (1-t) * h.2.1 + t * h'.2.1
  linear_combination (1-t) * h.2.2 + t * h'.2.2

/-- Every nontrivial segment in the strip has strictly convex energy,
including segments where the volume and entropy change together. -/
theorem segment_convex (hd : 0 < d) (hz : |z| ≤ window A d)
    {τ' s' : ℝ} (h : Strip A d τ s) (h' : Strip A d τ' s') (hne : τ' ≠ τ ∨ s' ≠ s) :
    StrictConvexOn ℝ (Set.Icc (0:ℝ) 1)
      (along (energy A (modified A d z)) τ s (τ'-τ) (s'-s)) := by
  let f := along (energy A (modified A d z)) τ s (τ'-τ) (s'-s)
  have hf (x : ℝ) : DifferentiableAt ℝ f x :=
    (energy_rate A d z τ s (τ'-τ) (s'-s) x).differentiableAt
  have hm : StrictMonoOn (deriv f) (Set.Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (second_rate A d z τ s (τ'-τ) (s'-s) x).continuousAt.continuousWithinAt)
    intro x hx
    rw [(second_rate A d z τ s (τ'-τ) (s'-s) x).deriv]
    exact positive_definite A hd hz (segment_in_strip A h h' (interior_subset hx))
      (hne.imp (fun hu => sub_ne_zero.mpr hu) (fun hu => sub_ne_zero.mpr hu))
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Icc _ _)
  intro x y w hx hw hxy hyw
  obtain ⟨r,hr,hr'⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivAt)
  obtain ⟨q,hq,hq'⟩ := exists_hasDerivAt_eq_slope f (deriv f) hyw
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivAt)
  exact hr'.symm.trans_lt ((hm ⟨hx.1.trans hr.1.le,hr.2.le.trans (hyw.le.trans hw.2)⟩
    ⟨hx.1.trans (hxy.le.trans hq.1.le),hq.2.le.trans hw.2⟩ (hr.2.trans hq.1)).trans_eq hq')

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.schur_margin
#print axioms Kasumi.Impact.CrystalStability.quadratic
#print axioms Kasumi.Impact.CrystalStability.positive_definite
#print axioms Kasumi.Impact.CrystalStability.stable
#print axioms Kasumi.Impact.CrystalStability.segment_in_strip
#print axioms Kasumi.Impact.CrystalStability.segment_convex
