import GeneralShockFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Pointwise gas characteristics. Mach here is measured in the lab;
the characteristic inequalities use velocity relative to the front. -/
noncomputable section
namespace Kasumi.General.Shock
open Coupled

def sound (ρ σ : ℝ) := Real.sqrt (deriv (fun z => pressure z σ) ρ)

def mach (b : Bulk.Field) (σ : Scalar) (x : X) :=
  Real.sqrt (∑ i, (b.v x i)^2) / sound (b.ρ x) (σ x)

theorem pressure_identity (ρ σ : ℝ) :
    pressure ρ σ = ρ^2 * deriv (fun z => caloric z σ) ρ := by
  simp only [pressure, caloric, ((hasDerivAt_id' ρ).const_mul σ).deriv]
  ring

theorem sound_eq (ρ σ : ℝ) : sound ρ σ = Real.sqrt (2 * σ * ρ) := by
  unfold sound pressure
  rw [(((hasDerivAt_id' ρ).pow 2).const_mul σ).deriv]
  congr 1
  ring

variable (f : Profile) (s : ℝ) (x : X)

variable (q : Strength)

theorem upstream :
    sound (((flow f s q).field false ()).ρ x) ((flow f s q).entropy false () x) = f.a x := by
  have ha := (f.pos x).ne'
  rw [sound_eq]
  conv_rhs => rw [← Real.sqrt_sq (f.pos x).le]
  congr 1
  change 2 * entropy f 1 q.up x * (1 / f.a x ^ 2) = _
  rw [q.up_eq]
  unfold entropy
  field_simp
  ring

theorem normal_mach :
    (((flow f s q).field false ()).v x 0 - s) /
      sound (((flow f s q).field false ()).ρ x) ((flow f s q).entropy false () x) = q.Q := by
  rw [upstream]
  change (s + q.Q * f.a x - s) / f.a x = _
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (f.pos x).ne']

theorem downstream :
    sound (((flow f s q).field true ()).ρ x) ((flow f s q).entropy true () x) =
      Real.sqrt (2 * q.down) * f.a x := by
  have ha := (f.pos x).ne'
  have hr := q.R_pos.ne'
  rw [sound_eq]
  conv_rhs => arg 2; rw [← Real.sqrt_sq (f.pos x).le]
  rw [← Real.sqrt_mul (mul_pos zero_lt_two q.down_pos).le]
  congr 1
  change 2 * entropy f q.R q.down x * (q.R / f.a x ^ 2) = _
  unfold entropy
  field_simp
  ring

theorem trailing_speed : q.Q / q.R < Real.sqrt (2 * q.down) := by
  have hr := q.R_pos
  have hq := q.Q_pos
  apply (Real.lt_sqrt (div_pos hq hr).le).mpr
  rw [Strength.down, div_pow, ← mul_div_assoc]
  apply (div_lt_div_iff₀ (pow_pos hr 2) (by positivity)).mpr
  nlinarith only [mul_pos (mul_pos (sub_pos.mpr q.compressive) (pow_pos hq 2)) (pow_pos hr 2)]

/-- Strictly supersonic before the jump and subsonic after it. -/
theorem acoustic :
    let u := (flow f s q).field false ()
    let d := (flow f s q).field true ()
    sound (u.ρ x) ((flow f s q).entropy false () x) < u.v x 0 - s ∧
    0 < d.v x 0 - s ∧ d.v x 0 - s < sound (d.ρ x) ((flow f s q).entropy true () x) := by
  dsimp only
  rw [upstream, downstream]
  change f.a x < s + q.Q * f.a x - s ∧ 0 < s + (q.Q / q.R) * f.a x - s ∧
    s + (q.Q / q.R) * f.a x - s < Real.sqrt (2 * q.down) * f.a x
  simp only [add_sub_cancel_left]
  exact ⟨lt_mul_of_one_lt_left (f.pos x) q.supersonic,
    mul_pos (div_pos q.Q_pos q.R_pos) (f.pos x),
    mul_lt_mul_of_pos_right (trailing_speed q) (f.pos x)⟩

theorem lab (M : ℝ) (hM : 0 ≤ M) (hx : f.a x = 1) :
    mach ((flow f (M-q.Q) q).field false ()) ((flow f (M-q.Q) q).entropy false ()) x = M := by
  rw [mach, upstream, hx, div_one]
  simp +decide [flow, field, velocityScale, hx, Fin.sum_univ_three, Real.sqrt_sq hM]

def exponential (α β : ℝ) : Profile where
  a z := Real.exp (α * z 2 + β * z 3)
  pos _ := Real.exp_pos _
  smooth := ((contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Slot))).add
    (contDiff_const.mul (contDiff_apply ℝ ℝ (3 : Slot)))).exp
  transverse _ _ hy hz := by rw [hy, hz]

def curl (b : Bulk.Field) (z : X) : Vec :=
  ![b.grad z 2 1 - b.grad z 1 2, b.grad z 0 2 - b.grad z 2 0, b.grad z 1 0 - b.grad z 0 1]

theorem curl_eq (α β r v h : ℝ) :
    curl (field (exponential α β) s r v h) x =
      ![0, v * β * (exponential α β).a x, -(v * α * (exponential α β).a x)] := by
  have d := (((((hasFDerivAt_apply (𝕜 := ℝ) (2 : Slot) x).const_mul α).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (3 : Slot) x).const_mul β)).exp).const_mul v).const_add s
  funext i
  fin_cases i <;> simp +decide [curl, Bulk.Field.grad, field, exponential, dx, d.fderiv,
    basis, Pi.single_apply] <;> ring

end Kasumi.General.Shock
#print axioms Kasumi.General.Shock.pressure_identity
#print axioms Kasumi.General.Shock.sound_eq
#print axioms Kasumi.General.Shock.upstream
#print axioms Kasumi.General.Shock.normal_mach
#print axioms Kasumi.General.Shock.downstream
#print axioms Kasumi.General.Shock.trailing_speed
#print axioms Kasumi.General.Shock.acoustic
#print axioms Kasumi.General.Shock.lab
#print axioms Kasumi.General.Shock.curl_eq
