import ImpactCrystalSpectrum

/-! Rankine-Hugoniot identities and strict first-family Lax inequalities
for the three longitudinal Eulerian currents. This concerns longitudinal
modes only. In particular no ordering of shear speeds is presumed. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def AxialLax (A : Crystal) (u : Caloric) (d w D a b : ℝ) : Prop :=
  let r := w - impedance A d * d
  let c := (1-d) * sound A d
  0 < sound A 0 ∧ 0 < c ∧ r-c < D ∧ D < w - sound A 0 ∧ D < r ∧
  (∀ k L, Characteristic A u k L 1 w a ↔
    L = w - sound A 0 ∨ L = w ∨ L = w + sound A 0) ∧
  (∀ k L, Characteristic A u k L (1-d) r b ↔
    L = r - c ∨ L = r ∨ L = r + c) ∧
  massFlux D (1-d) r b = massFlux D 1 w a ∧
  impulseFlux A u D (1-d) r b = impulseFlux A u D 1 w a ∧
  ∀ k, powerFlux A u k D (1-d) r b = powerFlux A u k D 1 w a

variable (A : Crystal) {d : ℝ}

theorem axial_traction {ν : Vec} (hn : dot ν ν = 1) {τ : ℝ} (ht : 0 < τ)
    (d z s : ℝ) (i : Axis) :
    dot (piola A ν (squeeze ν (1-τ)) i) ν +
      deriv (fun t => (modified A d z).U t s) τ * ν i =
        -pressure A (modified A d z) τ s * ν i := by
  rw [squeeze_traction A hn (show 1-τ < 1 by linarith only [ht]),impedance_sq,
    (volume_deriv A d z τ s).deriv,pressure_formula,load,theta]
  ring

theorem trace_values (hd : 0 < d) (z : ℝ) {δ : ℝ} (hδ : δ = 0 ∨ δ = d) :
    energy A (modified A d z) (1-δ) (entropyAt A d z δ) =
      (impedance A δ ^ 2)*δ^2/2 + A.T + A.p*δ ∧
    pressure A (modified A d z) (1-δ) (entropyAt A d z δ) =
      (impedance A δ ^ 2)*δ + A.p := by
  have hs := (shift_derivative d z _).unique (shift_flat hd z hδ)
  constructor
  · simp only [energy,modified,entropyAt,sub_add_cancel,specificEntropy,
      Real.exp_log (temperature_pos A δ),sub_sub_cancel,impedance_sq]
    rw [temperature]
    ring
  rw [pressure_formula,load,hs,impedance_sq]
  ring

theorem axial_jumps (hd : 0 < d) (hu : d < 1) (z w : ℝ) :
    let r := w - impedance A d * d
    let D := w - impedance A d
    let a := specificEntropy A 0
    let b := specificEntropy A d - z
    let u := modified A d z
    massFlux D (1-d) r b = massFlux D 1 w a ∧
    impulseFlux A u D (1-d) r b = impulseFlux A u D 1 w a ∧
    ∀ k, powerFlux A u k D (1-d) r b = powerFlux A u k D 1 w a := by
  have h₀ := trace_values A hd z (Or.inl rfl)
  have h₁ := trace_values A hd z (Or.inr rfl)
  rw [(entropy_ends A hd z).1,sub_zero] at h₀
  rw [(entropy_ends A hd z).2] at h₁
  have hL : massFlux (w - impedance A d) 1 w (specificEntropy A 0) = impedance A d := by
    rw [massFlux,sub_sub_cancel,div_one]
  have hR : massFlux (w - impedance A d) (1-d) (w - impedance A d * d)
      (specificEntropy A d - z) = impedance A d := by
    apply (div_eq_iff (sub_pos.mpr hu).ne').mpr
    ring
  refine ⟨hR.trans hL.symm,?_,fun k => ?_⟩
  · rw [impulseFlux,impulseFlux,hL,hR,h₀.2,h₁.2]
    ring
  rw [powerFlux,powerFlux,hL,hR,h₀.1,h₀.2,h₁.1,h₁.2]
  ring

theorem axial_lax (hd : 0 < d) (hu : d < 1) (z w : ℝ) :
    AxialLax A (modified A d z) d w (w - impedance A d)
      (specificEntropy A 0) (specificEntropy A d - z) := by
  obtain ⟨hl,hr⟩ := compressive A hd
  have ht := sub_pos.mpr hu
  refine ⟨sound_pos A 0,mul_pos ht (sound_pos A d),?_,?_,?_,fun k L => ?_,fun k L => ?_,
    axial_jumps A hd hu z w⟩
  · linarith only [mul_lt_mul_of_pos_left hr ht]
  · linarith only [hl]
  · linarith only [mul_pos (impedance_pos A d) ht]
  · simpa only [(entropy_ends A hd z).1,sub_zero,one_mul] using
      trace_spectrum A hd hu z (Or.inl rfl) k L w
  simpa only [(entropy_ends A hd z).2] using
    trace_spectrum A hd hu z (Or.inr rfl) k L (w - impedance A d * d)

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.axial_traction
#print axioms Kasumi.Impact.CrystalStability.trace_values
#print axioms Kasumi.Impact.CrystalStability.axial_jumps
#print axioms Kasumi.Impact.CrystalStability.axial_lax
