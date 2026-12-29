import ImpactCrystalWindow

/-! The material coordinate is specific volume at unit reference density.
All derivatives are of the sum of stored elastic and caloric energies.
The line direction varies volume and entropy simultaneously. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def along (f : ℝ → ℝ → ℝ) (τ s a c t : ℝ) := f (τ+t*a) (s+t*c)

def energy (A : Crystal) (u : Caloric) (τ s : ℝ) :=
  A.K/2 * (1-τ)^2 + A.B/4 * (1-τ)^4 + u.U τ s

def pressure (A : Crystal) (u : Caloric) (τ s : ℝ) :=
  -deriv (fun y => energy A u y s) τ

def load (A : Crystal) (d z τ s : ℝ) :=
  A.K * (1-τ) + A.B * (1-τ)^3 + A.p - theta d z τ s * shiftSlope d z τ

def coupling (d z τ s : ℝ) := theta d z τ s * shiftSlope d z τ

def schur (A : Crystal) (d z τ s : ℝ) :=
  A.K + 3 * A.B * (1-τ)^2 + theta d z τ s * bend d z τ

def stiffness (A : Crystal) (d z τ s : ℝ) :=
  schur A d z τ s + theta d z τ s * (shiftSlope d z τ)^2

/-- The energy derivative gives the Gibbs identity. The derivative of
the pressure is needed separately for the characteristic equation. -/
structure Gibbs (A : Crystal) (u : Caloric) (τ s T C M : ℝ) : Prop where
  first : ∀ a c, HasDerivAt (along (energy A u) τ s a c)
    (-pressure A u τ s * a + T * c) 0
  stress : ∀ a c, HasDerivAt (along (pressure A u) τ s a c) (-(C*a + M*c)) 0
  second : ∀ a c, HasDerivAt (deriv (along (energy A u) τ s a c))
    (C*a^2 + 2*M*a*c + T*c^2) 0

theorem axial_energy (A : Crystal) (u : Caloric) {ν : Vec} (hn : dot ν ν = 1) (τ s : ℝ) :
    jac (squeeze ν (1-τ)) = τ ∧
    energy A u τ s = stored A ν (squeeze ν (1-τ)) + u.U τ s := by
  rw [squeeze_jac hn,sub_sub_cancel,squeeze_stored A hn]
  exact ⟨rfl,rfl⟩

theorem affine_rate (τ a t : ℝ) : HasDerivAt (fun x => τ + x*a) a t :=
  (((hasDerivAt_id' t).mul_const a).const_add τ).congr_deriv (one_mul a)

theorem theta_rate (d z τ s a c t : ℝ) :
    HasDerivAt (along (theta d z) τ s a c)
      (theta d z (τ+t*a) (s+t*c) * (c + shiftSlope d z (τ+t*a) * a)) t :=
  ((affine_rate s c t).add
    ((shift_derivative d z _).comp t (affine_rate τ a t))).exp

variable (A : Crystal) (d z τ s a c t : ℝ)

theorem energy_rate :
    HasDerivAt (along (energy A (modified A d z)) τ s a c)
      (-load A d z (τ+t*a) (s+t*c) * a + theta d z (τ+t*a) (s+t*c) * c) t := by
  have h := (affine_rate τ a t).const_sub 1
  have hk := (h.pow 2).const_mul (A.K/2)
  have hb := (h.pow 4).const_mul (A.B/4)
  have hu := (theta_rate d z τ s a c t).add (h.const_mul A.p)
  apply ((hk.add hb).add hu).congr_deriv
  unfold load
  ring

theorem pressure_formula : pressure A (modified A d z) τ s = load A d z τ s := by
  have h := energy_rate A d z 0 s 1 0 τ
  unfold along at h
  simp only [mul_one,zero_add,mul_zero,add_zero] at h
  rw [pressure,h.deriv,neg_neg]

theorem pressure_rate :
    HasDerivAt (along (pressure A (modified A d z)) τ s a c)
      (-(stiffness A d z (τ+t*a) (s+t*c) * a + coupling d z (τ+t*a) (s+t*c) * c)) t := by
  have h := (affine_rate τ a t).const_sub 1
  have hw := ((h.const_mul A.K).add ((h.pow 3).const_mul A.B)).add_const A.p
  have hp := (theta_rate d z τ s a c t).mul ((bend_derivative d z _).comp t (affine_rate τ a t))
  unfold along
  simp only [pressure_formula]
  apply (hw.sub hp).congr_deriv
  simp only [along,Function.comp_apply,stiffness,schur,coupling]
  ring

theorem second_rate :
    HasDerivAt (deriv (along (energy A (modified A d z)) τ s a c))
      (stiffness A d z (τ+t*a) (s+t*c) * a^2 +
        2 * coupling d z (τ+t*a) (s+t*c) * a * c + theta d z (τ+t*a) (s+t*c) * c^2) t := by
  have h : deriv (along (energy A (modified A d z)) τ s a c) = fun x =>
      -along (pressure A (modified A d z)) τ s a c x * a +
      along (theta d z) τ s a c x * c := by
    funext x
    rw [(energy_rate A d z τ s a c x).deriv,along,pressure_formula]
    rfl
  rw [h]
  apply (((pressure_rate A d z τ s a c t).neg.mul_const a).add
    ((theta_rate d z τ s a c t).mul_const c)).congr_deriv
  unfold coupling
  ring

theorem gibbs : Gibbs A (modified A d z) τ s (theta d z τ s) (stiffness A d z τ s)
    (coupling d z τ s) := by
  constructor
  · intro a c
    simpa only [zero_mul,add_zero,pressure_formula] using energy_rate A d z τ s a c 0
  · intro a c
    simpa only [zero_mul,add_zero] using pressure_rate A d z τ s a c 0
  intro a c
  simpa only [zero_mul,add_zero] using second_rate A d z τ s a c 0

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.axial_energy
#print axioms Kasumi.Impact.CrystalStability.affine_rate
#print axioms Kasumi.Impact.CrystalStability.theta_rate
#print axioms Kasumi.Impact.CrystalStability.energy_rate
#print axioms Kasumi.Impact.CrystalStability.pressure_formula
#print axioms Kasumi.Impact.CrystalStability.pressure_rate
#print axioms Kasumi.Impact.CrystalStability.second_rate
#print axioms Kasumi.Impact.CrystalStability.gibbs
