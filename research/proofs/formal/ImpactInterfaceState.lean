import ImpactInterfaceSqueeze
import ImpactInterfaceUniform

/-! Unit reference density, unit heat capacity, positive background
pressure. The free compression parameter d is the loss of specific volume.
The upstream velocity v is arbitrary. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

def thermalEOS (A : Crystal) : Caloric where
  U := fun τ s => Real.exp s + A.p * (1-τ)
  increases := fun _ _ _ _ h => add_lt_add_right (Real.exp_lt_exp.mpr h) _

def temperature (A : Crystal) (d : ℝ) := A.T + A.B/4 * d^4
def specificEntropy (A : Crystal) (d : ℝ) := Real.log (temperature A d)
def speed (A : Crystal) (ν v : Vec) (d : ℝ) := dot ν v - impedance A d
def crystal (A : Crystal) (ν v : Vec) (d : ℝ) :=
  homogeneous (1-d)⁻¹ (temperature A d + A.p*d) (temperature A d) A.p
    (fun i => v i - impedance A d*d*ν i) (squeeze ν d) (stored A ν) (piola A ν) true

theorem temperature_pos (A : Crystal) (d : ℝ) : 0 < temperature A d :=
  add_pos_of_pos_of_nonneg A.warm
    (mul_nonneg (div_nonneg A.stiffening.le (by norm_num)) (by positivity))

variable (A : Crystal) {ν : Vec} (v : Vec) {d : ℝ}

theorem volume_crystal (d : ℝ) (x : X) : volume (crystal A ν v d) x = 1-d :=
  inv_inv _

theorem crystal_equations (hd : d < 1) (x : X) : Equations (crystal A ν v d) x 0 0 :=
  homogeneous_equations (inv_pos.mpr (sub_pos.mpr hd)) (crystal_potential A ν) x

theorem crystal_state (hn : dot ν ν = 1) (hd : d < 1) (x : X) :
    SolidState (crystal A ν v d) x ν (thermalEOS A) (specificEntropy A d) := by
  have ht : Real.exp (specificEntropy A d) = temperature A d := Real.exp_log (temperature_pos A d)
  refine ⟨rfl,inv_pos.mpr (sub_pos.mpr hd),?_,temperature_pos A d,?_,?_,?_,?_,?_⟩
  · change 0 < jac (squeeze ν d)
    rw [squeeze_jac hn]
    exact sub_pos.mpr hd
  · rw [volume_crystal]
    change temperature A d + A.p*d = Real.exp (specificEntropy A d) + A.p * (1-(1-d))
    rw [ht,sub_sub_cancel]
  · rw [volume_crystal]
    exact ((Real.hasDerivAt_exp _).add_const _).congr_deriv ht
  · rw [volume_crystal]
    convert (((hasDerivAt_id' (1-d)).const_sub 1).const_mul A.p).const_add
      (Real.exp (specificEntropy A d)) using 1
    change -A.p = _
    ring
  · change dot ν (0 : Vec) = 0
    simp [dot]
  funext i
  simp [viscousForce,crystal,homogeneous]

theorem crystal_jac (hn : dot ν ν = 1) (hd : d < 1) (x : X) :
    (crystal A ν v d).ρ x * jac ((crystal A ν v d).F x) = 1 := by
  change (1-d)⁻¹ * jac (squeeze ν d) = 1
  rw [squeeze_jac hn,inv_mul_cancel₀ (sub_pos.mpr hd).ne']

theorem crystal_reference (hn : dot ν ν = 1) (hd : d < 1) (x : X) :
    reference (crystal A ν v d) x ν = ν := by
  funext i
  change (∑ j, (1-d)⁻¹ * squeeze ν d j i * ν j) = ν i
  simp only [mul_assoc,←mul_sum]
  rw [squeeze_normal hn,←mul_assoc,inv_mul_cancel₀ (sub_pos.mpr hd).ne',one_mul]

theorem crystal_speed (hn : dot ν ν = 1) (d : ℝ) (x : X) :
    dot ν ((crystal A ν v d).v x) = dot ν v - impedance A d*d := by
  have hv : dot ν ((crystal A ν v d).v x) = dot ν v - impedance A d*d*dot ν ν := by
    simp only [crystal,homogeneous,dot,mul_sub,sum_sub_distrib,mul_sum,
      mul_left_comm (ν _) (impedance A d*d)]
  rw [hv,hn,mul_one]

theorem upstream_rate (d : ℝ) (x : X) :
    rate (crystal A ν v 0) x ν (speed A ν v d) = impedance A d := by
  simp [rate,crystal,homogeneous,speed]

theorem downstream_rate (hn : dot ν ν = 1) (hd : d < 1) (x : X) :
    rate (crystal A ν v d) x ν (speed A ν v d) = impedance A d := by
  rw [rate,crystal_speed A v hn,speed]
  change (1-d)⁻¹ * _ = _
  rw [show dot ν v - impedance A d*d - (dot ν v - impedance A d) = (1-d)*impedance A d
    by ring,←mul_assoc,inv_mul_cancel₀ (sub_pos.mpr hd).ne',one_mul]

theorem crystal_work (hn : dot ν ν = 1) (hd : d < 1) (δ : ℝ) (x : X) :
    work (crystal A ν v 0) (crystal A ν v δ) (crystal A ν v d) x =
      impedance A d ^ 2 * d * δ + A.p * δ := by
  rw [work,volume_crystal,volume_crystal]
  change contract (piola A ν (squeeze ν d)) (squeeze ν δ - squeeze ν 0) -
    A.p * (1-δ-(1-0)) = _
  rw [squeeze_work A hn hd]
  ring

theorem crystal_entropy (hd : 0 < d) : specificEntropy A 0 < specificEntropy A d := by
  apply Real.log_lt_log (temperature_pos A _)
  have hp := A.stiffening
  simp only [temperature,zero_pow (by decide : 4 ≠ 0),mul_zero,add_zero]
  exact lt_add_of_pos_right _ (by positivity)

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.temperature_pos
#print axioms Kasumi.Impact.Interface.volume_crystal
#print axioms Kasumi.Impact.Interface.crystal_equations
#print axioms Kasumi.Impact.Interface.crystal_state
#print axioms Kasumi.Impact.Interface.crystal_jac
#print axioms Kasumi.Impact.Interface.crystal_reference
#print axioms Kasumi.Impact.Interface.crystal_speed
#print axioms Kasumi.Impact.Interface.upstream_rate
#print axioms Kasumi.Impact.Interface.downstream_rate
#print axioms Kasumi.Impact.Interface.crystal_work
#print axioms Kasumi.Impact.Interface.crystal_entropy
