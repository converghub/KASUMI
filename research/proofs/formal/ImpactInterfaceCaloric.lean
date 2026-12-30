import ImpactInterfacePulse
import ImpactInterfaceIdentify

/-! The same two fields can carry different solid heat splits if the
thermal equation of state is unknown. A smooth volume-dependent entropy
shift has zero first and second derivatives at both traces. This preserves
pressure, temperature, energy, deformation, stress and every current at
the traces. The shift changes the constitutive function. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled PhaseAffine

def shift (d z τ : ℝ) :=
  let y := (1-τ)/d
  z * (10*y^3 - 15*y^4 + 6*y^5)

def shiftSlope (d z τ : ℝ) :=
  let y := (1-τ)/d
  (-30) * z * y^2 * (1-y)^2 / d

def modified (A : Crystal) (d z : ℝ) : Caloric where
  U := fun τ s => Real.exp (s + shift d z τ) + A.p*(1-τ)
  increases := fun _ _ _ _ h => add_lt_add_right
    (Real.exp_lt_exp.mpr (add_lt_add_right h _)) _

theorem shift_left (d z : ℝ) : shift d z 1 = 0 := by simp [shift]

theorem shift_right {d : ℝ} (hd : 0 < d) (z : ℝ) : shift d z (1-d) = z := by
  norm_num [shift,div_self hd.ne']

theorem shift_derivative (d z τ : ℝ) : HasDerivAt (shift d z) (shiftSlope d z τ) τ := by
  have h := ((hasDerivAt_id' τ).const_sub 1).div_const d
  convert ((((h.pow 3).const_mul 10).sub ((h.pow 4).const_mul 15)).add
    ((h.pow 5).const_mul 6)).const_mul z using 1
  unfold shiftSlope
  ring

theorem slope_flat {d : ℝ} (hd : 0 < d) (z : ℝ) {δ : ℝ} (hδ : δ = 0 ∨ δ = d) :
    HasDerivAt (shiftSlope d z) 0 (1-δ) := by
  have h := ((hasDerivAt_id' (1-δ)).const_sub 1).div_const d
  apply ((((h.pow 2).const_mul (-30*z)).mul ((h.const_sub 1).pow 2)).div_const d).congr_deriv
  rcases hδ with rfl|rfl <;> simp [div_self hd.ne']

theorem shift_flat {d : ℝ} (hd : 0 < d) (z : ℝ) {δ : ℝ} (hδ : δ = 0 ∨ δ = d) :
    HasDerivAt (shift d z) 0 (1-δ) := by
  apply (shift_derivative _ _ _).congr_deriv
  rcases hδ with rfl|rfl <;> simp [shiftSlope,div_self hd.ne']

variable (A : Crystal) {ν : Vec} (v : Vec) {d : ℝ}

theorem modified_state (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (z : ℝ) {δ : ℝ} (hδ : δ = 0 ∨ δ = d) (x : X) :
    SolidState (crystal A ν v δ) x ν (modified A d z)
      (specificEntropy A δ - shift d z (1-δ)) := by
  have ht : Real.exp (specificEntropy A δ) = temperature A δ := Real.exp_log (temperature_pos A δ)
  have hδ' : δ < 1 := by rcases hδ with rfl|rfl <;> linarith
  have h := crystal_state A v hn hδ' x
  refine ⟨h.solid,h.density,h.orientation,h.temperature,?_,?_,?_,h.adiabatic,h.inviscid⟩
  · rw [volume_crystal]
    change temperature A δ + A.p*δ = Real.exp (_ + shift d z (1-δ)) + A.p*(1-(1-δ))
    rw [sub_add_cancel,ht,sub_sub_cancel]
  · rw [volume_crystal]
    have hs := ((hasDerivAt_id' (specificEntropy A δ - shift d z (1-δ))).add_const
      (shift d z (1-δ))).exp
    apply (hs.add_const (A.p*(1-(1-δ)))).congr_deriv
    rw [sub_add_cancel,ht,mul_one]
    rfl
  rw [volume_crystal]
  have hs := ((shift_flat hd z hδ).const_add (specificEntropy A δ - shift d z (1-δ))).exp
  apply (hs.add (((hasDerivAt_id' (1-δ)).const_sub 1).const_mul A.p)).congr_deriv
  change _ = -A.p
  ring

theorem modified_front (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    {z : ℝ} (hz : specificEntropy A 0 + z ≤ specificEntropy A d) (x : X) :
    SolidFront (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d)
      (modified A d z) (specificEntropy A 0) (specificEntropy A d - z) := by
  have h := crystal_front A v hn hd hu x
  have hl := modified_state A v hn hd hu z (Or.inl rfl) x
  have hr := modified_state A v hn hd hu z (Or.inr rfl) x
  rw [sub_zero,shift_left,sub_zero] at hl
  rw [shift_right hd] at hr
  refine ⟨hl,hr,h.potential,h.commonW,h.commonP,h.massReference,h.direction,h.crossing,h.mass,
    h.hadamard,h.impulse,h.hugoniot,?_⟩
  rw [upstream_rate]
  exact mul_nonneg (impedance_pos A d).le (sub_nonneg.mpr (le_sub_iff_add_le.mpr hz))

theorem modified_heat (hd : 0 < d) (z : ℝ) (x : X) :
    heating (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d)
      (modified A d z) (specificEntropy A 0) (specificEntropy A d - z) =
      impedance A d * (temperature A d - Real.exp (specificEntropy A 0 + z)) := by
  have ht : Real.exp (specificEntropy A d) = temperature A d := Real.exp_log (temperature_pos A d)
  simp only [heating,upstream_rate,if_pos (impedance_pos A d).le,volume_crystal,modified,
    shift_right hd,sub_add_cancel,ht,add_sub_add_right_eq_sub]

theorem realize_heat (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    {q : ℝ} (hq : 0 ≤ q) (hmax : q < impedance A d * temperature A d) :
    ∃ z, ∀ x,
      SolidFront (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d)
        (modified A d z) (specificEntropy A 0) (specificEntropy A d - z) ∧
      heating (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d)
        (modified A d z) (specificEntropy A 0) (specificEntropy A d - z) = q := by
  let m := impedance A d
  let θ := temperature A d - q / m
  have hm : 0 < m := impedance_pos A d
  have ht : 0 < θ := sub_pos.mpr ((div_lt_iff₀ hm).mpr (by rwa [mul_comm]))
  have hq' : θ ≤ temperature A d := sub_le_self _ (div_nonneg hq hm.le)
  let z := Real.log θ - specificEntropy A 0
  have hz : specificEntropy A 0 + z = Real.log θ := add_sub_cancel _ _
  refine ⟨z,fun x => ⟨modified_front A v hn hd hu (hz.le.trans (Real.log_le_log ht hq')) x,?_⟩⟩
  rw [modified_heat A v hd,hz,Real.exp_log ht]
  change m * (temperature A d - (temperature A d - q / m)) = q
  rw [sub_sub_cancel,mul_div_cancel₀ q hm.ne']

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.shift_left
#print axioms Kasumi.Impact.Interface.shift_right
#print axioms Kasumi.Impact.Interface.shift_derivative
#print axioms Kasumi.Impact.Interface.slope_flat
#print axioms Kasumi.Impact.Interface.shift_flat
#print axioms Kasumi.Impact.Interface.modified_state
#print axioms Kasumi.Impact.Interface.modified_front
#print axioms Kasumi.Impact.Interface.modified_heat
#print axioms Kasumi.Impact.Interface.realize_heat
