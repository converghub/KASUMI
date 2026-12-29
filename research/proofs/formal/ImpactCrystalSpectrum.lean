import ImpactCrystalCurrent

/-! The Eulerian characteristic speeds are obtained from all three
conservation laws, including the entropy mode of the energy equation. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

variable {A : Crystal} {u : Caloric} {τ s T C M : ℝ}

theorem dispersion (h : Gibbs A u τ s T C M) (ht : 0 < τ) (hT : 0 < T) (hC : 0 < C)
    (k L w : ℝ) :
    Characteristic A u k L τ w s ↔ massFlux L τ w s = 0 ∨ massFlux L τ w s ^ 2 = C := by
  let j := massFlux L τ w s
  constructor
  · rintro ⟨a,b,c,hne,hnull⟩
    obtain ⟨hb,hj,hc⟩ := (null_iff h ht hT k L w a b c).mp hnull
    rcases hc with hz|hc
    · exact Or.inl hz
    have ha : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      simp [hb,hc] at hne
    right
    rw [hb,hc,mul_zero,add_zero,←mul_assoc,←sq] at hj
    exact mul_right_cancel₀ ha hj
  rintro (hz|hj)
  · refine ⟨-M,0,C,Or.inr (Or.inr hC.ne'),(null_iff h ht hT k L w _ _ _).mpr ?_⟩
    exact ⟨by rw [hz,zero_mul],by ring,Or.inl hz⟩
  refine ⟨1,j,0,Or.inl one_ne_zero,(null_iff h ht hT k L w _ _ _).mpr ?_⟩
  exact ⟨(mul_one j).symm,by unfold j; rw [←sq,hj,mul_one,mul_zero,add_zero],Or.inr rfl⟩

theorem spectrum (h : Gibbs A u τ s T C M) (ht : 0 < τ) (hT : 0 < T) (hC : 0 < C)
    (k L w : ℝ) :
    Characteristic A u k L τ w s ↔
      L = w - τ * Real.sqrt C ∨ L = w ∨ L = w + τ * Real.sqrt C := by
  rw [dispersion h ht hT hC,massFlux,←Real.sq_sqrt hC.le,Real.sqrt_sq (Real.sqrt_nonneg C)]
  rw [sq_eq_sq_iff_eq_or_eq_neg,div_eq_iff ht.ne',div_eq_iff ht.ne',div_eq_iff ht.ne']
  constructor
  · rintro (h₁|h₁|h₁)
    · exact Or.inr (Or.inl (by linarith only [h₁]))
    · exact Or.inl (by linarith only [h₁])
    exact Or.inr (Or.inr (by linarith only [h₁]))
  rintro (h₁|h₁|h₁)
  · exact Or.inr (Or.inl (by linarith only [h₁]))
  · exact Or.inl (by linarith only [h₁])
  exact Or.inr (Or.inr (by linarith only [h₁]))

def entropyAt (A : Crystal) (d z δ : ℝ) :=
  specificEntropy A δ - shift d z (1-δ)

theorem entropy_ends (A : Crystal) {d : ℝ} (hd : 0 < d) (z : ℝ) :
    entropyAt A d z 0 = specificEntropy A 0 ∧
    entropyAt A d z d = specificEntropy A d - z := by
  simp only [entropyAt,sub_zero,shift_left,shift_right hd,and_self]

theorem sound_pos (A : Crystal) (δ : ℝ) : 0 < sound A δ := by
  have hk := A.bulk
  have hb := A.stiffening
  unfold sound
  positivity

theorem trace_gibbs (A : Crystal) {d : ℝ} (hd : 0 < d) (z : ℝ) {δ : ℝ}
    (hδ : δ = 0 ∨ δ = d) :
    Gibbs A (modified A d z) (1-δ) (entropyAt A d z δ)
      (temperature A δ) (sound A δ ^ 2) 0 := by
  have hT : theta d z (1-δ) (entropyAt A d z δ) = temperature A δ := by
    rw [theta,entropyAt,sub_add_cancel,specificEntropy,Real.exp_log (temperature_pos A δ)]
  have hs := (shift_derivative d z _).unique (shift_flat hd z hδ)
  have hC : sound A δ ^ 2 = A.K + 3 * A.B * δ^2 := by
    have hk := A.bulk
    have hb := A.stiffening
    exact Real.sq_sqrt (by positivity)
  simpa only [stiffness,schur,coupling,hT,hs,bend_flat hd z hδ,mul_zero,add_zero,
    zero_pow (by decide : 2 ≠ 0),sub_sub_cancel,hC] using
    gibbs A d z (1-δ) (entropyAt A d z δ)

theorem trace_spectrum (A : Crystal) {d : ℝ} (hd : 0 < d) (hu : d < 1) (z : ℝ)
    {δ : ℝ} (hδ : δ = 0 ∨ δ = d) (k L w : ℝ) :
    Characteristic A (modified A d z) k L (1-δ) w (entropyAt A d z δ) ↔
      L = w - (1-δ) * sound A δ ∨ L = w ∨ L = w + (1-δ) * sound A δ := by
  have ht : 0 < 1-δ := by rcases hδ with rfl|rfl <;> linarith
  rw [spectrum (trace_gibbs A hd z hδ) ht (temperature_pos A δ)
    (sq_pos_of_pos (sound_pos A δ)),Real.sqrt_sq (sound_pos A δ).le]

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.dispersion
#print axioms Kasumi.Impact.CrystalStability.spectrum
#print axioms Kasumi.Impact.CrystalStability.entropy_ends
#print axioms Kasumi.Impact.CrystalStability.sound_pos
#print axioms Kasumi.Impact.CrystalStability.trace_gibbs
#print axioms Kasumi.Impact.CrystalStability.trace_spectrum
