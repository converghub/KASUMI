import ImpactRelaxResidual

/-! Exact worst-case iteration heat under a common residual rate cap.
The extremizer remains in the physical interval and does not require
any linearization of the terminal kinetic energy. -/
noncomputable section
namespace Kasumi.Impact.Relax

def extremal (u h ε : ℝ) (i : ℕ) := ε + be (u-ε) h i

variable {u h ε : ℝ}

theorem extremal_path (hh : 0 < h) (he : 0 ≤ ε) (hu : ε ≤ u) (N : ℕ) :
    Admissible u (extremal u h ε) N := by
  refine ⟨?_,fun i _ => ?_⟩
  · rw [extremal,initial_be]
    ring
  have hp := sub_nonneg.mpr hu
  have hq : 0 ≤ be (u-ε) h i := by unfold be; positivity
  have hr : be (u-ε) h i ≤ u-ε := div_le_self hp (one_le_pow₀ (le_add_of_nonneg_right hh.le))
  rw [extremal,abs_of_nonneg (add_nonneg he hq)]
  linarith only [hr]

theorem extremal_observed (u : ℝ) (hh : 0 < h) (ε : ℝ) (i : ℕ) :
    observed h (extremal u h ε) i = ε*h := by
  have p := be_resolves (u-ε) hh i
  unfold observed extremal residual
  unfold residual at p
  linarith only [p]

theorem extremal_cap (u : ℝ) (hh : 0 < h) (he : 0 ≤ ε) (N : ℕ) :
    Capped h ε (extremal u h ε) N := by
  intro i _
  rw [extremal_observed _ hh,abs_of_nonneg (mul_nonneg he hh.le)]

theorem extremal_heat (hu : 0 < u) (hh : 0 < h) (he : 0 ≤ ε) (N : ℕ) :
    |(be u h N)^2 - (extremal u h ε N)^2| = heatRadius u h ε N := by
  have eq : extremal u h ε N = be u h N + radius h ε N := by
    unfold extremal be radius
    ring
  have hr : 0 ≤ radius h ε N :=
    sub_nonneg.mpr (div_le_self he (one_le_pow₀ (le_add_of_nonneg_right hh.le)))
  have hs := pow_le_pow_left₀ (be_pos hu hh N).le (le_add_of_nonneg_right hr) 2
  rw [eq,abs_of_nonpos (sub_nonpos.mpr hs),heatRadius]
  ring

theorem sharp (hu : 0 < u) (hh : 0 < h) (he : 0 ≤ ε) (he' : ε ≤ u) (N : ℕ) :
    IsGreatest {v | ∃ w, Admissible u w N ∧ Capped h ε w N ∧ v = |(be u h N)^2 - (w N)^2|}
      (heatRadius u h ε N) := by
  refine ⟨⟨extremal u h ε,extremal_path hh he he' N,extremal_cap u hh he N,
    (extremal_heat hu hh he N).symm⟩,?_⟩
  rintro v ⟨w,hw,hc,rfl⟩
  exact heat_bound hu hh hw.1 hc

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.extremal_path
#print axioms Kasumi.Impact.Relax.extremal_observed
#print axioms Kasumi.Impact.Relax.extremal_cap
#print axioms Kasumi.Impact.Relax.extremal_heat
#print axioms Kasumi.Impact.Relax.sharp
