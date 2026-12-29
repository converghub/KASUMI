import ImpactLedger
import ImpactCalibration

/-! Physical sections for the caloric current. The derivative of the
product of pressure and sound speed recovers the pressure up to a
constant. The corresponding density product needs no scaling. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

def energyDensity (a : Fluid) := a.ρ * internal a

/-- Reference cube to the unit normal interval, including a collapsed cell. -/
theorem slice_profile (t l r : ℝ) (B : Body) (g : ℝ → ℝ)
    (h : ∀ z : X, z 0 = t → B.ρ z * B.e z = g (z 1)) :
    slice t l r (test 1 (Channel.caloric.flow B)) =
      ∫ u in (0:ℝ)..1, (r-l) * g (l+(r-l)*u) := by
  have he : footprint 0 1 = Set.Icc (0 : Vec) 1 := by
    rw [footprint,show ![0,0,0] = (0 : Vec) by funext i; fin_cases i <;> rfl,
      show ![1,1,1] = (1 : Vec) by funext i; fin_cases i <;> rfl]
  rw [←footprint_time zero_le_one (fun u => (r-l) * g (l+(r-l)*u)),he]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  let z : X := ![t,l+(r-l)*y 0,y 1,y 2]
  change (r-l) * (1 * (B.ρ z * 1 * B.e z + 0)) = (r-l) * g (z 1)
  rw [one_mul,mul_one,add_zero,h z rfl]

theorem slice_axial (t : ℝ) {l r : ℝ} (hl : l ≤ r) (B : Body) (g : ℝ → ℝ)
    (h : ∀ z : X, z 0 = t → B.ρ z * B.e z = g (z 1)) :
    slice t l r (test 1 (Channel.caloric.flow B)) = ∫ x in l..r, g x := by
  rw [slice_profile t l r B g h,intervalIntegral.integral_of_le hl,
    ←integral_Icc_eq_integral_Ioc,fibre_integral g hl,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]

theorem slice_uniform (t l r : ℝ) (B : Body) (E : ℝ)
    (h : ∀ z : X, z 0 = t → B.ρ z * B.e z = E) :
    slice t l r (test 1 (Channel.caloric.flow B)) = (r-l) * E := by
  rw [slice_profile t l r B (fun _ => E) h]
  simp

theorem slice_branch (t l r : ℝ) (a : Fluid) (u : ℝ) (f : Scalar) :
    slice t l r (test 1 (Channel.caloric.flow (Pulse.branch a u f))) =
      (r-l) * energyDensity a :=
  slice_uniform t l r _ _ (fun _ _ => rfl)

variable (a : Fluid) (u : ℝ) {s x : ℝ}

def fanPrimitive (s : ℝ) :=
  -(Fan.P a u s * Fan.C a u s) / (a.g.γ * Fan.slope a + Fan.beta a) / (a.g.γ-1) +
    a.g.pInf * s - a.g.q * (Fan.rho a u s * Fan.C a u s)

theorem fan_primitive_deriv (hc : 0 < Fan.C a u s) :
    HasDerivAt (fanPrimitive a u) (Fan.rho a u s * Fan.e a u s) s := by
  have h₁ : HasDerivAt (fun v => -(Fan.P a u v * Fan.C a u v) /
      (a.g.γ * Fan.slope a + Fan.beta a)) (Fan.P a u s) s := by
    have hk := add_pos (mul_pos (zero_lt_one.trans a.g.exponent) (Fan.slope_pos a))
      (Fan.beta_pos a)
    apply (((Fan.P_deriv a u hc).mul (Fan.C_deriv a u s)).neg.div_const _).congr_deriv
    rw [div_mul_cancel₀ _ hc.ne',div_eq_iff hk.ne']
    ring
  have h₂ : HasDerivAt (fun v => Fan.rho a u v * Fan.C a u v) (-Fan.rho a u s) s := by
    apply ((Fan.rho_deriv a u hc).mul (Fan.C_deriv a u s)).congr_deriv
    rw [div_mul_cancel₀ _ hc.ne',←Fan.slope_eq]
    ring
  apply (((h₁.div_const (a.g.γ-1)).add ((hasDerivAt_id' s).const_mul a.g.pInf)).sub
    (h₂.const_mul a.g.q)).congr_deriv
  rw [Fan.e,mul_add,mul_div_cancel₀ _ (Fan.rho_pos a u hc).ne']
  ring

def fanStorage (x : ℝ) :=
  (a.P * a.c - (a.P + x) * Fan.cStar a x) /
    (a.g.γ * Fan.slope a + Fan.beta a) / (a.g.γ-1) +
    a.g.pInf * (Fan.tail a u x - Fan.head a u) +
    a.g.q * (a.ρ * a.c - Fan.rhoStar a x * Fan.cStar a x)

theorem fan_storage_integral (hx : -a.P < x) (hn : x < 0) :
    (∫ s in Fan.head a u..Fan.tail a u x, Fan.rho a u s * Fan.e a u s) =
      fanStorage a u x := by
  have hc : ∀ s ∈ Set.uIcc (Fan.head a u) (Fan.tail a u x), 0 < Fan.C a u s := by
    rw [Set.uIcc_of_le (Fan.ordered a u hx hn).1.le]
    exact fun _ hs => Fan.C_pos a u hx hs.2
  have hi : ContinuousOn (fun s => Fan.rho a u s * Fan.e a u s)
      (Set.uIcc (Fan.head a u) (Fan.tail a u x)) := by
    intro s hs
    obtain ⟨_,hr,_,he,_⟩ := Fan.profile_smooth a u (hc s hs)
    exact (hr.continuousAt.mul he.continuousAt).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => fan_primitive_deriv a u (hc s hs)) hi.intervalIntegrable]
  obtain ⟨hC,_,hr,hP⟩ := Fan.head_values a u
  obtain ⟨_,hr',hP'⟩ := Fan.tail_values a u hx
  simp only [fanPrimitive,fanStorage,hC,hr,hP,Fan.C_tail,hr',hP']
  ring

theorem fan_storage_slice (f : ℝ → ℝ) (hx : -a.P < x) (hn : x < 0) {t : ℝ} (ht : 0 < t) :
    slice t (Fan.head a u * t) (Fan.tail a u x * t)
      (test 1 (Channel.caloric.flow (Fan.Shear.body a u f 0 0))) = t * fanStorage a u x := by
  let g := fun s => Fan.rho a u s * Fan.e a u s
  have h := mul_le_mul_of_nonneg_right (Fan.ordered a u hx hn).1.le ht.le
  rw [slice_axial t h _ (fun y => g (y/t)),intervalIntegral.integral_comp_div g ht.ne',
    smul_eq_mul,mul_div_cancel_right₀ _ ht.ne',mul_div_cancel_right₀ _ ht.ne']
  · exact congrArg (t * ·) (fan_storage_integral a u hx hn)
  intro z hz
  change g (Fan.xi 0 0 z) = g (z 1 / t)
  rw [Fan.xi,hz,sub_zero,sub_zero]

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.slice_profile
#print axioms Kasumi.Impact.Film.slice_axial
#print axioms Kasumi.Impact.Film.slice_uniform
#print axioms Kasumi.Impact.Film.slice_branch
#print axioms Kasumi.Impact.Film.fan_primitive_deriv
#print axioms Kasumi.Impact.Film.fan_storage_integral
#print axioms Kasumi.Impact.Film.fan_storage_slice
