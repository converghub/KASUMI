import medium_fb_shell

/-! Material interpretation of the reduced work balance. The area label y
satisfies r² = q + 2y, R² = b² + 2y. In particular r dr = dy. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

variable {d : LoadModel} {q i j : ℝ}

theorem shell_inverse_integral (hq : 0 < q) (hi : 0 ≤ i) (hij : i ≤ j) (k : ℝ) :
    (∫ y in i..j, k/(q+2*y)) = k/2*(Real.log (q+2*j)-Real.log (q+2*i)) := by
  have hp (y) (hy : y ∈ uIcc i j) : 0 < q+2*y := by
    rw [uIcc_of_le hij] at hy
    linarith [hy.1]
  have hc : ContinuousOn (fun y => k/(q+2*y)) (uIcc i j) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun y hy => (hp y hy).ne')
  have hd (y) (hy : y ∈ uIcc i j) :
      HasDerivAt (fun x => k/2*Real.log (q+2*x)) (k/(q+2*y)) y := by
    have ht := ((hasDerivAt_id' y).const_mul 2).const_add q
    refine ((ht.log (hp y hy).ne').const_mul (k/2)).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,mul_sub]

theorem shell_viscous_integral (hq : 0 < q) (hi : 0 ≤ i) (hij : i ≤ j) (μ h : ℝ) :
    (∫ y in i..j, 4*μ*(h/(q+2*y))^2) = 2*μ*h^2*(1/(q+2*i)-1/(q+2*j)) := by
  have hp (y) (hy : y ∈ uIcc i j) : 0 < q+2*y := by
    rw [uIcc_of_le hij] at hy
    linarith [hy.1]
  have hc : ContinuousOn (fun y => 4*μ*(h/(q+2*y))^2) (uIcc i j) :=
    continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun y hy => (hp y hy).ne')).pow 2)
  have hd (y) (hy : y ∈ uIcc i j) :
      HasDerivAt (fun x => -2*μ*h^2/(q+2*x)) (4*μ*(h/(q+2*y))^2) y := by
    have ht := ((hasDerivAt_id' y).const_mul 2).const_add q
    refine ((hasDerivAt_const y (-2*μ*h^2)).div ht (hp y hy).ne').congr_deriv ?_
    rw [div_pow]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

/-- Kinetic energy density plus the isochoric elastic strain energy in the
two principal stretch ratios, with axial stretch equal to one. -/
def shellSolidDensity (d : LoadModel) (q h y : ℝ) :=
  d.ρs/2*h^2/(q+2*y) + d.G/2*((q+2*y)/(d.b^2+2*y) + (d.b^2+2*y)/(q+2*y)-2)

def shellPrimitive (d : LoadModel) (q h y : ℝ) :=
  d.ρs/4*h^2*Real.log (q+2*y) +
    d.G/4*(q-d.b^2)*(Real.log (d.b^2+2*y)-Real.log (q+2*y))

theorem shell_solid_integral (hd : ShellPositive d) (hq : 0 < q) (h : ℝ) :
    (∫ y in d.L..(d.L+d.A), shellSolidDensity d q h y) =
      shellPrimitive d q h (d.L+d.A)-shellPrimitive d q h d.L := by
  have hp (y) (hy : y ∈ uIcc d.L (d.L+d.A)) : 0 < q+2*y ∧ 0 < d.b^2+2*y := by
    rw [uIcc_of_le (le_add_of_nonneg_right hd.hA.le)] at hy
    have := hd.hL.trans_le hy.1
    exact ⟨by positivity,by positivity⟩
  have hc : ContinuousOn (shellSolidDensity d q h) (uIcc d.L (d.L+d.A)) := by
    intro y hy
    obtain ⟨hu,hv⟩ := hp y hy
    apply ContinuousAt.continuousWithinAt
    unfold shellSolidDensity
    fun_prop (disch := positivity)
  have hf (y) (hy : y ∈ uIcc d.L (d.L+d.A)) :
      HasDerivAt (shellPrimitive d q h) (shellSolidDensity d q h y) y := by
    obtain ⟨hu,hv⟩ := hp y hy
    have hs := (hasDerivAt_id' y).const_mul 2
    have hu' := (hs.const_add q).log hu.ne'
    have hv' := (hs.const_add (d.b^2)).log hv.ne'
    refine ((hu'.const_mul (d.ρs/4*h^2)).add
      ((hv'.sub hu').const_mul (d.G/4*(q-d.b^2)))).congr_deriv ?_
    unfold shellSolidDensity
    field_simp
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hf hc.intervalIntegrable

theorem shell_integrals (hd : ShellPositive d) (hq : 0 < q) (h : ℝ) :
    shellStore d q h = (∫ y in (0:ℝ)..d.L, d.ρl/2*h^2/(q+2*y)) +
      (∫ y in d.L..(d.L+d.A), shellSolidDensity d q h y) ∧
    shellDrag d q h = (∫ y in (0:ℝ)..d.L, d.α*h^2/(q+2*y)) ∧
    shellLiquid d q h = (∫ y in (0:ℝ)..d.L, 4*d.μ*(h/(q+2*y))^2) ∧
    shellSolid d q h = (∫ y in d.L..(d.L+d.A), 4*d.η*(h/(q+2*y))^2) := by
  simp only [shell_inverse_integral hq le_rfl hd.hL.le,shell_solid_integral hd hq,
    shell_viscous_integral hq le_rfl hd.hL.le,
    shell_viscous_integral hq hd.hL.le (le_add_of_nonneg_right hd.hA.le),mul_zero,add_zero]
  refine ⟨?_,rfl,rfl,rfl⟩
  unfold shellStore shellPrimitive loadMass
  ring

end Kasumi.FreeBoundary.Medium.Annulus

#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_inverse_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_viscous_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_solid_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_integrals
