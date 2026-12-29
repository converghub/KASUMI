import ImpactBathFourier
import ImpactBathContact

/-! Local entropy balance for each constituent, including the transverse
entropy current. The interface is isothermal and has no surface storage.
The same shear and drag that enter the energy equation contribute to
the entropy balance, together with a strictly positive Fourier term. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled

def wetEntropy (a : Fluid) (b : Bool) (z : X) :=
  effCv a b z * (Real.log a.P - a.g.γ * Real.log a.ρ)

def wetEntropyFlux (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) : Current :=
  let B := wet d a u b i
  fun k z => mass B k z * wetEntropy a b z + Fin.cases 0 (B.q z) k / B.θ z

def wetProduction (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) (z : X) :=
  let B := wet d a u b i
  let m := bath d a u b
  (viscosity B z + PhaseDrag.heat (velocities m z) (m.resistance z) i) / B.θ z +
    conductivity d a b z * (∑ j : Axis, (dx j.succ B.θ z)^2) / (B.θ z)^2

variable (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) (z : X)

theorem wet_entropy_eos (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    wetEntropy a b z = StiffPhase.s (effEOS a b z hz) (wetGas d a u b i z) := rfl

theorem wet_entropy_diff (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (wetEntropy a b) z :=
  (effCv_diff a b z hz).mul_const _

theorem wet_entropy_advected (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    Pulse.material u (lateral d b i) (wetEntropy a b) z = 0 := by
  have e (k : Slot) (hk : k ≠ 2) : dx k (wetEntropy a b) z = 0 := by
    unfold wetEntropy
    rw [Chart.product (effCv_diff a b z hz) (differentiableAt_const _),
      effCv_fixed a b z hz k hk]
    simp [dx]
  simp only [Pulse.material,e 0 (by decide),e 1 (by decide),e 3 (by decide),mul_zero,add_zero]

theorem wet_entropy_current :
    wetEntropyFlux d a u b i = crossCurrent (wet d a u b i) (wetEntropy a b)
      (fun x => (wet d a u b i).q x 1 / (wet d a u b i).θ x) := by
  funext k x
  have h : Fin.cases 0 ((wet d a u b i).q x) k =
      if k = 2 then (wet d a u b i).q x 1 else 0 := by
    fin_cases k <;> rfl
  simp only [wetEntropyFlux,crossCurrent,h,ite_div,zero_div]

theorem wet_q_deriv :
    dx 2 (fun x => (wet d a u b i).q x 1) z =
      a.ρ * (fluidRate d + drift d (z 0)^2) := by
  change dx 2 (fun x => a.ρ * fluidFlux d b x) z = _
  rw [Chart.product (differentiableAt_const _) ((flux_smooth d b).differentiable le_rfl z),
    flux_dx]
  simp [dx]

theorem wet_temp_square :
    (∑ j : Axis, (dx j.succ (wet d a u b i).θ z)^2) =
      (dx 2 (wet d a u b i).θ z)^2 := by
  simp +decide [Fin.sum_univ_three,wet_temp_dx,basis,Pi.single_apply]

theorem wet_temp_gradient (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∑ j : Axis, (dx j.succ (wet d a u b i).θ z)^2 := by
  rw [wet_temp_square,wet_temp_dx]
  have h : sign b + y b z ≠ 0 := by
    intro he
    have k := congrArg (sign b * ·) he
    simp only [mul_add,←pow_two,sign_sq,mul_zero] at k
    exact (add_pos_of_pos_of_nonneg one_pos (distance_bounds b z hz).1).ne' k
  simp [basis]
  exact sq_pos_of_ne_zero (mul_ne_zero (baseTemp_pos a).ne' h)

theorem wet_entropy_rate (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    divergence (wetEntropyFlux d a u b i) z = wetProduction d a u b i z := by
  let B := wet d a u b i
  have ht := (wet_temp_smooth d a u b i).differentiable le_rfl z
  have hp := wet_temp_pos d a u b i z hz
  have hq : ContDiff ℝ 1 (fun x => B.q x 1) :=
    (contDiff_const (c := a.ρ)).mul (flux_smooth d b)
  have hd : DifferentiableAt ℝ (fun x => B.q x 1 / B.θ x) z :=
    (hq.contDiffAt.div (wet_temp_smooth d a u b i).contDiffAt hp.ne').differentiableAt le_rfl
  rw [wet_entropy_current,wet_cross d a u b i z _ _ (wet_entropy_diff a b z hz) hd,
    wet_entropy_advected d a u b i z hz,mul_zero,zero_add]
  have r := (along (hq.differentiable le_rfl z) 2).div (along ht 2)
    (by rw [ray_zero]; exact hp.ne')
  have f : B.q z 1 = -conductivity d a b z * dx 2 B.θ z :=
    wet_fourier d a u b i z hz 1
  rw [(along hd 2).unique r,ray_zero,f]
  simp only [B,wet_q_deriv,wetProduction,wet_temp_square,wet_drag,wet_loss]
  field_simp
  ring

theorem wet_production_pos (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    0 < wetProduction d a u b i z := by
  have hp := wet_temp_pos d a u b i z hz
  simp only [wetProduction,wet_loss,wet_drag]
  exact add_pos (div_pos (add_pos (mul_pos a.density (fluid_pos d))
    (mul_pos a.density (sq_pos_of_pos (drift_pos d (z 0))))) hp)
    (div_pos (mul_pos (conductivity_pos d a b z hz)
      (wet_temp_gradient d a u b i z hz)) (sq_pos_of_pos hp))

theorem wet_entropy_positive (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    0 < divergence (wetEntropyFlux d a u b i) z := by
  rw [wet_entropy_rate d a u b i z hz]
  exact wet_production_pos d a u b i z hz

theorem lip_entropy :
    wetEntropyFlux d a u b i 2 (lip b z) =
      a.ρ * (sign b * jointRate d) / (3 * baseTemp a) := by
  have e : mass (wet d a u b i) 2 (lip b z) = 0 := mul_zero a.ρ
  rw [wet_entropy_current,crossCurrent,e,joint_temp]
  simp [wet,fluidFlux,lip_eq]

theorem joint_entropy :
    wetEntropyFlux d a u true i 2 (lip true z) - wetEntropyFlux d a u false i 2 (lip false z) =
      Contact.slip (joint d a u i z) / (3 * baseTemp a) ∧
      0 < Contact.slip (joint d a u i z) / (3 * baseTemp a) := by
  rw [lip_entropy,lip_entropy,joint_heat]
  constructor
  · simp [sign]
    ring
  · exact div_pos (mul_pos (mul_pos zero_lt_two a.density) (joint_pos d))
      (mul_pos (by norm_num) (baseTemp_pos a))

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.wet_entropy_eos
#print axioms Kasumi.Impact.Film.wet_entropy_diff
#print axioms Kasumi.Impact.Film.wet_entropy_advected
#print axioms Kasumi.Impact.Film.wet_entropy_current
#print axioms Kasumi.Impact.Film.wet_q_deriv
#print axioms Kasumi.Impact.Film.wet_temp_square
#print axioms Kasumi.Impact.Film.wet_temp_gradient
#print axioms Kasumi.Impact.Film.wet_entropy_rate
#print axioms Kasumi.Impact.Film.wet_production_pos
#print axioms Kasumi.Impact.Film.wet_entropy_positive
#print axioms Kasumi.Impact.Film.lip_entropy
#print axioms Kasumi.Impact.Film.joint_entropy
