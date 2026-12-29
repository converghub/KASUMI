import ImpactCrystalRankOne

/-! Legendre-Hadamard positivity including entropy variations. The base
deformation has vanishing transverse strain, but the test polarizations
and propagation directions are unrestricted three-dimensional vectors. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine
open Finset

def shearCurve (R Q : Mat) (t : ℝ) :=
  ∑ i, ∑ j, (t*R i j + t^2*Q i j)^2

def shearRate (R Q : Mat) (t : ℝ) :=
  ∑ i, ∑ j, 2 * (t*R i j + t^2*Q i j) * (R i j + 2*t*Q i j)

def fullCurve (A : Crystal) (ν : Vec) (u : Caloric) (F : Mat) (s : ℝ)
    (a b : Vec) (c t : ℝ) :=
  stored A ν (variation F a b t) + u.U (jac (variation F a b t)) (s+t*c)

def Strong (A : Crystal) (ν : Vec) (u : Caloric) (d : ℝ) : Prop :=
  ∀ F s, strain ν F = 0 → Strip A d (jac F) s →
    ∀ a b c, (a ≠ 0 ∧ b ≠ 0) ∨ c ≠ 0 →
      0 < deriv (deriv (fullCurve A ν u F s a b c)) 0

theorem strain_polynomial (r q t : ℝ) :
    HasDerivAt (fun y => y*r + y^2*q) (r + 2*t*q) t := by
  have h := hasDerivAt_id' t
  apply ((h.mul_const r).add ((h.pow 2).mul_const q)).congr_deriv
  ring

theorem shear_rate (R Q : Mat) (t : ℝ) : HasDerivAt (shearCurve R Q) (shearRate R Q t) t := by
  apply HasDerivAt.sum (u:=univ)
  intro i _
  apply HasDerivAt.sum (u:=univ)
  intro j _
  apply ((strain_polynomial (R i j) (Q i j) t).pow 2).congr_deriv
  ring

theorem shear_second (R Q : Mat) : HasDerivAt (shearRate R Q) (2 * contract R R) 0 := by
  have h (r q : ℝ) : HasDerivAt (fun t => 2 * (t*r + t^2*q) * (r + 2*t*q)) (2 * (r*r)) 0 := by
    have hp := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const q).const_add r)
    apply (((strain_polynomial r q 0).const_mul 2).mul hp).congr_deriv
    ring
  simp only [contract,mul_sum]
  exact HasDerivAt.sum (u:=univ) fun i _ =>
    HasDerivAt.sum (u:=univ) fun j _ => h (R i j) (Q i j)

variable (A : Crystal) {ν : Vec} {F : Mat}

theorem full_split (hF : strain ν F = 0) (u : Caloric) (s : ℝ) (a b : Vec) (c : ℝ) :
    fullCurve A ν u F s a b c = fun t =>
      along (energy A u) (jac F) s (jacRate F a b) c t +
      A.μ/4 * shearCurve (linearStrain ν F a b) (quadraticStrain ν F a b) t := by
  funext t
  have h : contract (strain ν (variation F a b t)) (strain ν (variation F a b t)) =
      shearCurve (linearStrain ν F a b) (quadraticStrain ν F a b) t := by
    simp only [contract,expanded_strain,hF,Pi.zero_apply,zero_add,shearCurve,←sq]
  rw [fullCurve,stored,h,affine_jacobian,along,energy]
  ring

theorem full_second (hF : strain ν F = 0) (d z s : ℝ) (a b : Vec) (c : ℝ) :
    let τ := jac F
    let J := jacRate F a b
    let R := linearStrain ν F a b
    HasDerivAt (deriv (fullCurve A ν (modified A d z) F s a b c))
      (stiffness A d z τ s * J^2 + 2 * coupling d z τ s * J * c + theta d z τ s * c^2 +
        A.μ/2 * contract R R) 0 := by
  let R := linearStrain ν F a b
  let Q := quadraticStrain ν F a b
  let f := along (energy A (modified A d z)) (jac F) s (jacRate F a b) c
  have hd : deriv (fullCurve A ν (modified A d z) F s a b c) =
      fun t => deriv f t + A.μ/4 * shearRate R Q t := by
    funext t
    rw [full_split A hF]
    have h := energy_rate A d z (jac F) s (jacRate F a b) c t
    exact (h.add ((shear_rate R Q t).const_mul (A.μ/4))).deriv.trans
      (congrArg (fun y => y + A.μ/4 * shearRate R Q t) h.deriv.symm)
  rw [hd]
  apply (((gibbs A d z (jac F) s).second (jacRate F a b) c).add
    ((shear_second R Q).const_mul (A.μ/4))).congr_deriv
  unfold R
  ring

theorem strong (ν : Vec) {d z : ℝ} (hd : 0 < d) (hu : d < 1) (hz : |z| ≤ window A d) :
    Strong A ν (modified A d z) d := by
  intro F s hF hs a b c hne
  rw [(full_second A hF d z s a b c).deriv]
  have hμ := half_pos A.shear
  by_cases h : jacRate F a b ≠ 0 ∨ c ≠ 0
  · exact add_pos_of_pos_of_nonneg (positive_definite A hd hz hs h)
      (mul_nonneg hμ.le (square_nonneg _))
  push_neg at h
  obtain ⟨hj,hc⟩ := h
  obtain ⟨ha,hb⟩ := hne.resolve_right (not_not.mpr hc)
  have hf : 0 < jac F := (sub_pos.mpr hu).trans_le hs.1
  simp only [hj,hc,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  exact mul_pos hμ (shear_positive ν hf ha hb hj)

theorem compressed_strong (hn : dot ν ν = 1) {d z τ s : ℝ} (hd : 0 < d) (hu : d < 1)
    (hz : |z| ≤ window A d) (hs : Strip A d τ s) (a b : Vec) (c : ℝ)
    (hne : (a ≠ 0 ∧ b ≠ 0) ∨ c ≠ 0) :
    0 < deriv (deriv (fullCurve A ν (modified A d z) (squeeze ν (1-τ)) s a b c)) 0 := by
  apply strong A ν hd hu hz _ s (squeeze_strain hn _) _ a b c hne
  rwa [squeeze_jac hn,sub_sub_cancel]

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.strain_polynomial
#print axioms Kasumi.Impact.CrystalStability.shear_rate
#print axioms Kasumi.Impact.CrystalStability.shear_second
#print axioms Kasumi.Impact.CrystalStability.full_split
#print axioms Kasumi.Impact.CrystalStability.full_second
#print axioms Kasumi.Impact.CrystalStability.strong
#print axioms Kasumi.Impact.CrystalStability.compressed_strong
