import ImpactRimEntropyFlux

/-! The signed heat exchange matters in each stream. The measured
heat divergence is viscosity plus drag minus the outgoing exchange.
Fourier conduction supplies the remaining entropy production. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (i : Bool) (m : Flow.State Bool) (x : X)

def thermalSupply :=
  viscosity (m.phase i) x + PhaseDrag.heat (velocities m x) (m.resistance x) i -
    PhaseDrag.lap (m.exchange x) (fun k => (m.phase k).θ x) i

def volumeEntropy :=
  let B := m.phase i
  thermalSupply i m x / B.θ x - (∑ k : Axis, B.q x k * dx k.succ B.θ x) / (B.θ x)^2

variable (d : Rail.Drive) (a : Fluid) (u J : ℝ) (b : Bool)

theorem layer_supply : thermalSupply i (Rail.pair d a u J b) x =
    a.ρ * (Rail.visc d b x * Rail.rate d x^2 + Rail.production d i x) := by
  rw [thermalSupply,Rail.drag,Rail.transfer]
  change viscosity (Rail.body d a u J b i) x + _ - _ = _
  rw [Rail.loss,Rail.production]
  ring

theorem layer_heat_derivative :
    dx 2 (fun z => (Rail.body d a u J b i).q z 1) x = thermalSupply i (Rail.pair d a u J b) x := by
  change dx 2 (fun z => a.ρ * Rail.exported d b i z) x = _
  rw [Chart.product (differentiableAt_const _) ((Rail.exported_smooth d b i).differentiable
    le_rfl x),Rail.exported_dx,layer_supply]
  simp [dx]

theorem layer_heat_balance :
    (∑ k : Axis, dx k.succ (fun z => (Rail.body d a u J b i).q z k) x) =
      thermalSupply i (Rail.pair d a u J b) x := by
  rw [Fin.sum_univ_three]
  change dx 1 (fun _ => 0) x + dx 2 (fun z => (Rail.body d a u J b i).q z 1) x +
    dx 3 (fun _ => 0) x = _
  rw [layer_heat_derivative]
  simp [dx]

theorem layer_fourier_entropy :
    let B := Rail.body d a u J b i
    volumeEntropy i (Rail.pair d a u J b) x =
      thermalSupply i (Rail.pair d a u J b) x / B.θ x +
      Rail.cond d a b i x * (∑ k : Axis, (dx k.succ B.θ x)^2) / (B.θ x)^2 := by
  have h := Rail.fourier d a u J b i x
  dsimp only [volumeEntropy,Rail.pair]
  simp only [h,pow_two,mul_assoc,←Finset.mul_sum]
  ring

theorem layer_entropy_pos (hx : x ∈ Rail.domain d) (hy : 0 < x 2) :
    0 < volumeEntropy i (Rail.pair d a u J b) x := by
  have ht := Rail.regular_temperature d a u J b i x hx.2.2
  rw [layer_fourier_entropy,layer_supply]
  have hs := add_pos_of_nonneg_of_pos
    (mul_nonneg (Rail.visc_pos d b x hx).le (sq_nonneg (Rail.rate d x)))
    (Rail.production_pos d i x)
  exact add_pos_of_pos_of_nonneg (div_pos (mul_pos a.density hs) ht)
    (div_nonneg (mul_nonneg (Rail.cond_pos d a b i x hx hy).le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))

theorem layer_divergence (hy : x 2 < 2) :
    divergence (conductingCurrent d a u J b i (Rail.factor i)) x =
      volumeEntropy i (Rail.pair d a u J b) x := by
  let B := Rail.body d a u J b i
  let s := fun z => Rail.entropy a (Rail.factor i z)
  have hs : DifferentiableAt ℝ s x := Rail.label_diff i x hy _
  have hp := Rail.regular_temperature d a u J b i x hy
  have hq : ContDiff ℝ 1 (fun z => B.q z 1) :=
    (contDiff_const (c := a.ρ)).mul (Rail.exported_smooth d b i)
  have ht := Rail.temp_smooth d a u J b i
  have hd : DifferentiableAt ℝ (fun z => B.q z 1 / B.θ z) x :=
    (hq.contDiffAt.div ht.contDiffAt hp.ne').differentiableAt le_rfl
  have h := (along (hq.differentiable le_rfl x) 2).div (along (ht.differentiable le_rfl x) 2)
    (by rw [ray_zero]; exact hp.ne')
  change divergence (Film.crossCurrent B s (fun z => B.q z 1 / B.θ z)) x = _
  rw [Rail.carried d a u J b i x _ _ hs hd,←Rail.convection d a u J b i x s hs,
    (Rail.advected d a u J b i x hy).2,zero_add,(along hd 2).unique h,ray_zero]
  have he : (∑ k : Axis, B.q x k * dx k.succ B.θ x) = B.q x 1 * dx 2 B.θ x := by
    rw [Fin.sum_univ_three]
    change 0 * _ + _ + 0 * _ = _
    rw [zero_mul,zero_mul,zero_add,add_zero]
    rfl
  change (dx 2 (fun z => B.q z 1) x * B.θ x - B.q x 1 * dx 2 B.θ x) / (B.θ x)^2 =
    thermalSupply i (Rail.pair d a u J b) x / B.θ x -
      (∑ k : Axis, B.q x k * dx k.succ B.θ x) / (B.θ x)^2
  rw [he]
  simp only [B,layer_heat_derivative]
  field_simp
  ring

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.layer_supply
#print axioms Kasumi.Impact.Atlas.Rim.layer_heat_derivative
#print axioms Kasumi.Impact.Atlas.Rim.layer_heat_balance
#print axioms Kasumi.Impact.Atlas.Rim.layer_fourier_entropy
#print axioms Kasumi.Impact.Atlas.Rim.layer_entropy_pos
#print axioms Kasumi.Impact.Atlas.Rim.layer_divergence
