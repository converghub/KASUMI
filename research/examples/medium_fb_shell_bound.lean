import medium_fb_shell_integral

/-! A bound on the change of the outer radius using just the elastic
energy of the wall. No reference pressure or gas state enters this bound. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

variable {d : LoadModel} {q : ℝ}

theorem shell_elastic_bound (hd : ShellPositive d) (hq : 0 < q) :
    d.A*(d.G/2*(q-d.b^2)^2/((q+2*(d.L+d.A))*(d.b^2+2*(d.L+d.A)))) ≤
      shellStore d q 0 := by
  have hL := hd.hL
  have hA := hd.hA
  have hG := hd.hG
  have hLA := le_add_of_nonneg_right (a := d.L) hA.le
  let c := d.G/2*(q-d.b^2)^2/((q+2*(d.L+d.A))*(d.b^2+2*(d.L+d.A)))
  have hl (y) (hy : y ∈ Icc d.L (d.L+d.A)) : c ≤ shellSolidDensity d q 0 y := by
    have hy' := hL.trans_le hy.1
    have hp : 0 < q+2*y := by positivity
    have hr : 0 < d.b^2+2*y := by positivity
    calc
      c ≤ d.G/2*(q-d.b^2)^2/((q+2*y)*(d.b^2+2*y)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul (by linarith [hy.2]) (by linarith [hy.2]) hr.le (by positivity)
      _ = shellSolidDensity d q 0 y := by
        unfold shellSolidDensity
        field_simp
        ring
  have hc : ContinuousOn (shellSolidDensity d q 0) (uIcc d.L (d.L+d.A)) := by
    rw [uIcc_of_le hLA]
    intro y hy
    have hy' := hL.trans_le hy.1
    apply ContinuousAt.continuousWithinAt
    unfold shellSolidDensity
    fun_prop (disch := positivity)
  have he : shellStore d q 0 = ∫ y in d.L..(d.L+d.A), shellSolidDensity d q 0 y := by
    simpa using (shell_integrals hd hq 0).1
  rw [he]
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hLA
    (intervalIntegrable_const (c := c)) hc.intervalIntegrable hl
  simpa only [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] using hi

theorem shell_radius_bound (hd : ShellPositive d) (hq : 0 < q) (h : ℝ) :
    loadMass d q*h^2/2 + d.G*d.A/(2*(d.b^2+2*(d.L+d.A)))*
      (Real.sqrt (q+2*(d.L+d.A))-Real.sqrt (d.b^2+2*(d.L+d.A)))^2 ≤
        shellStore d q h := by
  have hL := hd.hL
  have hA := hd.hA
  have hG := hd.hG
  let u := q+2*(d.L+d.A)
  let v := d.b^2+2*(d.L+d.A)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hm : (Real.sqrt u-Real.sqrt v)^2*u ≤ (q-d.b^2)^2 := by
    have hi : u ≤ (Real.sqrt u+Real.sqrt v)^2 := by
      nlinarith [Real.sq_sqrt hu.le,Real.sqrt_nonneg u,Real.sqrt_nonneg v]
    refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq ?_
    rw [← mul_pow,mul_comm,← sq_sub_sq,Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
    unfold u v
    ring
  have he : shellStore d q h = loadMass d q*h^2/2 + shellStore d q 0 := by
    simp [shellStore]
  rw [he]
  apply add_le_add_left
  refine le_trans ?_ (shell_elastic_bound hd hq)
  change d.G*d.A/(2*v)*(Real.sqrt u-Real.sqrt v)^2 ≤
    d.A*(d.G/2*(q-d.b^2)^2/(u*v))
  calc
    _ = d.G*d.A/(2*(u*v))*((Real.sqrt u-Real.sqrt v)^2*u) := by field_simp; ring
    _ ≤ d.G*d.A/(2*(u*v))*(q-d.b^2)^2 := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp; ring

end Kasumi.FreeBoundary.Medium.Annulus

#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_elastic_bound
#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_radius_bound
