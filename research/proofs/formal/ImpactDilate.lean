import ImpactDilateFourier

/-! Local entropy production in the liquid release. The specific entropy
equals the incoming strip value by the isentropic pressure law and the
transported heat capacity. The transverse entropy current supplies the
drag and conduction terms, including strictly positive production at
the insulating contact. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled

variable (d : Setup) (a : Fluid) (u x t : ℝ) (b i : Bool) {z : X}

def entropyFlux : Current :=
  let B := branch d a u x t b i
  fun k r => mass B k r * wetEntropy a b r + Fin.cases 0 (B.q r) k / B.θ r

def production (z : X) :=
  let B := branch d a u x t b i
  let m := system d a u x t b
  (viscosity B z + PhaseDrag.heat (velocities m z) (m.resistance z) i) / B.θ z +
    transverseK d a u x t b z * (dx 2 B.θ z)^2 / (B.θ z)^2

theorem entropy_advection (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    (∑ k, mass (branch d a u x t b i) k z * dx k (wetEntropy a b) z) = 0 := by
  have h (k : Slot) (hk : k ≠ 2) : dx k (wetEntropy a b) z = 0 := by
    unfold wetEntropy
    rw [Chart.product (effCv_diff a b z hz) (differentiableAt_const _),
      effCv_fixed a b z hz k hk]
    simp [dx]
  rw [Fin.sum_univ_four,transverse_mass]
  simp only [h 0 (by decide),h 1 (by decide),h 3 (by decide),mul_zero,zero_mul,add_zero]

theorem entropy_current :
    entropyFlux d a u x t b i = crossCurrent (branch d a u x t b i) (wetEntropy a b)
      (fun r => (branch d a u x t b i).q r 1 / (branch d a u x t b i).θ r) := by
  funext k r
  have h : Fin.cases 0 ((branch d a u x t b i).q r) k =
      if k = 2 then (branch d a u x t b i).q r 1 else 0 := by
    fin_cases k <;> rfl
  simp only [entropyFlux,crossCurrent,h,ite_div,zero_div]

theorem entropy_rate (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z))
    (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    divergence (entropyFlux d a u x t b i) z = production d a u x t b i z := by
  let B := branch d a u x t b i
  have hθ := temp_smooth d a u x t b i ht hc
  have hp := temp_pos d a u x t b i hc hz
  have hq := flux_smooth d a u x t b i ht hc
  have hd : DifferentiableAt ℝ (fun r => B.q r 1 / B.θ r) z :=
    (hq.div hθ hp.ne').differentiableAt le_rfl
  rw [entropy_current,cross_rate d a u x t b i ht hc (wet_entropy_diff a b z hz) hd,
    entropy_advection d a u x t b i hz,zero_add]
  have r := (along (hq.differentiableAt le_rfl) 2).div (along (hθ.differentiableAt le_rfl) 2)
    (by rw [ray_zero]; exact hp.ne')
  have f : B.q z 1 = -transverseK d a u x t b z * dx 2 B.θ z := by
    simpa [jointNormal,B] using fourier d a u x t b i ht hc hz 1
  rw [(along hd 2).unique r,ray_zero,f]
  simp only [B,flux_dx d a u x t b i ht hc,production,viscous,drag_heat,zero_add]
  field_simp
  ring

theorem production_positive (hc : 0 < Fan.C a u (Fan.xi x t z))
    (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    0 < production d a u x t b i z := by
  have hp := temp_pos d a u x t b i hc hz
  simp only [production,viscous,zero_add]
  exact add_pos_of_pos_of_nonneg (div_pos (drag_positive d a u x t b i hc) hp)
    (div_nonneg (mul_nonneg (transverse_nonneg d a u x t b hc hz) (sq_nonneg _)) (sq_nonneg _))

theorem entropy_positive (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z))
    (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    0 < divergence (entropyFlux d a u x t b i) z := by
  rw [entropy_rate d a u x t b i ht hc hz]
  exact production_positive d a u x t b i hc hz

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.entropy_advection
#print axioms Kasumi.Impact.Film.Release.entropy_current
#print axioms Kasumi.Impact.Film.Release.entropy_rate
#print axioms Kasumi.Impact.Film.Release.production_positive
#print axioms Kasumi.Impact.Film.Release.entropy_positive
