import medium_fb_shell_integral

/-! Reconstruct the physical radial equation and the pointwise power law
for each layer. The stress is given in material coordinates and its radial
gradient is taken at fixed time. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

def shellRadius (q y : ℝ) := Real.sqrt (q+2*y)

def shellAccel (q h a y : ℝ) := a/shellRadius q y - h^2/(shellRadius q y)^3

def shellStress (q : ℝ) (T : ℝ → ℝ) (r : ℝ) := T ((r^2-q)/2)

structure ShellLocal (d : LoadModel) (q h : ℝ → ℝ) (t a : ℝ) (T U : ℝ → ℝ) : Prop where
  motion : ∀ y, 0 ≤ y →
    HasDerivAt (fun s => shellRadius (q s) y) (h t/shellRadius (q t) y) t ∧
    HasDerivAt (fun s => h s/shellRadius (q s) y) (shellAccel (q t) (h t) a y) t
  liquid : ∀ y ∈ Icc 0 d.L,
    let r := shellRadius (q t) y
    HasDerivAt (shellStress (q t) T)
      (d.ρl*shellAccel (q t) (h t) a y + d.α*h t/r + 4*d.μ*h t/r^3) r ∧
    HasDerivAt (fun s => d.ρl/2*(h s)^2/(q s+2*y))
      (h t*deriv T y - d.α*(h t)^2/(q t+2*y) - 4*d.μ*(h t/(q t+2*y))^2) t
  solid : ∀ y ∈ Icc d.L (d.L+d.A),
    let r := shellRadius (q t) y
    HasDerivAt (shellStress (q t) U)
      (d.ρs*shellAccel (q t) (h t) a y + 4*d.η*h t/r^3 +
        d.G*(r^2/(d.b^2+2*y)-(d.b^2+2*y)/r^2)/r) r ∧
    HasDerivAt (fun s => shellSolidDensity d (q s) (h s) y)
      (h t*deriv U y - 4*d.η*(h t/(q t+2*y))^2) t

theorem shell_stress_gradient {q y c : ℝ} {T : ℝ → ℝ} (hq : 0 < q)
    (hy : 0 ≤ y) (hf : HasDerivAt T c y) :
    HasDerivAt (shellStress q T) (c*shellRadius q y) (shellRadius q y) := by
  have hk : ((shellRadius q y)^2-q)/2 = y := by
    rw [shellRadius,Real.sq_sqrt (by positivity)]
    ring
  have hr : HasDerivAt (fun r => (r^2-q)/2) (shellRadius q y) (shellRadius q y) :=
    ((((hasDerivAt_id' (shellRadius q y)).pow 2).sub_const q).div_const 2).congr_deriv
      (by norm_num)
  have ht : HasDerivAt T c (((shellRadius q y)^2-q)/2) := hk.symm ▸ hf
  exact ht.comp (shellRadius q y) hr

theorem shell_local {d : LoadModel} {q h T U : ℝ → ℝ} {t a P g : ℝ}
    (hd : ShellPositive d) (hq : 0 < q t)
    (hu : HasDerivAt q (2*h t) t) (hv : HasDerivAt h a t)
    (hb : LoadBalance d (q t) (h t) a P g T U) : ShellLocal d q h t a T U := by
  have hr (y : ℝ) (hy : 0 ≤ y) : 0 < shellRadius (q t) y := by
    unfold shellRadius
    positivity
  have hs (y : ℝ) (hy : 0 ≤ y) : q t+2*y = (shellRadius (q t) y)^2 :=
    (Real.sq_sqrt (by positivity)).symm
  refine ⟨?_,?_,?_⟩
  · intro y hy
    have hp : 0 < q t+2*y := by positivity
    have hm : HasDerivAt (fun s => shellRadius (q s) y) (h t/shellRadius (q t) y) t := by
      refine ((hu.add_const (2*y)).sqrt hp.ne').congr_deriv ?_
      unfold shellRadius
      ring
    have hR := hr y hy
    refine ⟨hm,(hv.div hm hR.ne').congr_deriv ?_⟩
    unfold shellAccel
    field_simp
    ring
  · intro y hy
    have hR := hr y hy.1
    have hp : 0 < q t+2*y := by linarith [hy.1]
    have hT := hb.1 y hy
    refine ⟨(shell_stress_gradient hq hy.1 hT).congr_deriv ?_,?_⟩
    · unfold shellAccel bandGradient
      rw [hs y hy.1]
      field_simp
      ring
    · refine (((hv.pow 2).const_mul (d.ρl/2)).div (hu.add_const (2*y)) hp.ne').congr_deriv ?_
      rw [hT.deriv]
      norm_num [bandGradient]
      field_simp
      ring
  · intro y hy
    have hy' := hd.hL.trans_le hy.1
    have hR := hr y hy'.le
    have hp : 0 < q t+2*y := by positivity
    have ho : 0 < d.b^2+2*y := by positivity
    have hU := hb.2.1 y hy
    refine ⟨(shell_stress_gradient hq hy'.le hU).congr_deriv ?_,?_⟩
    · unfold shellAccel bandGradient springGradient
      rw [hs y hy'.le]
      field_simp
      ring
    · have hf := hu.add_const (2*y)
      have hk := ((hv.pow 2).const_mul (d.ρs/2)).div hf hp.ne'
      have hw := ((hf.div_const (d.b^2+2*y)).add
        ((hasDerivAt_const t (d.b^2+2*y)).div hf hp.ne')).sub_const 2
      refine (hk.add (hw.const_mul (d.G/2))).congr_deriv ?_
      rw [hU.deriv]
      norm_num [bandGradient,springGradient]
      field_simp
      ring

end Kasumi.FreeBoundary.Medium.Annulus

#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_stress_gradient
#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_local
