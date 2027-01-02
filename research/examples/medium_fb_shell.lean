import medium_fb_shell_base

/-! Work balance for any differentiable motion of the liquid and solid
annuli, including reversal and rest. No pressure law is prescribed. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

theorem shell_log_antitone {x y A : ℝ} (hA : 0 < A) (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (y+2*A)-Real.log y ≤ Real.log (x+2*A)-Real.log x := by
  have hy := hx.trans_le hxy
  have hu : 0 < x+2*A := by positivity
  have hv : 0 < y+2*A := by positivity
  rw [← Real.log_div hv.ne' hy.ne', ← Real.log_div hu.ne' hx.ne']
  apply Real.log_le_log (div_pos hv hy)
  rw [div_le_div_iff₀ hy hx]
  nlinarith [mul_le_mul_of_nonneg_left hxy hA.le]

theorem shell_positive {d : LoadModel} {q : ℝ} (hd : ShellPositive d) (hq : 0 < q)
    (h : ℝ) : loadMass d q*h^2/2 ≤ shellStore d q h ∧
      0 ≤ shellDrag d q h ∧ 0 ≤ shellLiquid d q h ∧ 0 ≤ shellSolid d q h := by
  obtain ⟨hL,hA,_,_,hG,hα,hμ,hη⟩ := hd
  have hu : 0 < q+2*d.L := by positivity
  have hqu : q ≤ q+2*d.L := by linarith
  have huv : q+2*d.L ≤ q+2*(d.L+d.A) := by linarith
  refine ⟨le_add_of_nonneg_right ?_,mul_nonneg (by positivity) ?_,
    mul_nonneg (by positivity) ?_,mul_nonneg (by positivity) ?_⟩
  · rw [mul_assoc,mul_add (2 : ℝ) d.L d.A,← add_assoc,← add_assoc]
    apply mul_nonneg (by positivity)
    rcases le_total q (d.b^2) with hqb|hbq
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hqb)
      exact sub_nonpos.mpr (shell_log_antitone hA hu (by linarith))
    · apply mul_nonneg (sub_nonneg.mpr hbq)
      exact sub_nonneg.mpr (shell_log_antitone hA (by positivity) (by linarith))
  · exact sub_nonneg.mpr (Real.log_le_log hq hqu)
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le hq hqu)
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le hu huv)

theorem shell_inertia {d : LoadModel} {q : ℝ} (hd : ShellPositive d) (hq : 0 < q) :
    d.ρl*d.L/(q+2*d.L) ≤ loadMass d q := by
  obtain ⟨hL,hA,hl,hs,_,_,_,_⟩ := hd
  have hu : 0 < q+2*d.L := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hu)
  rw [Real.log_div hq.ne' hu.ne'] at hlog
  have hv := sub_nonneg.mpr (Real.log_le_log hu
    (show q+2*d.L ≤ q+2*(d.L+d.A) by linarith))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) hv)
  calc
    d.ρl*d.L/(q+2*d.L) = d.ρl/2*(1-q/(q+2*d.L)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem shell_rate {d : LoadModel} {q h : ℝ → ℝ} {t a : ℝ}
    (hd : ShellPositive d) (hq : 0 < q t)
    (hu : HasDerivAt q (2*h t) t) (hv : HasDerivAt h a t) :
    HasDerivAt (fun s => shellStore d (q s) (h s))
      (h t*(loadMass d (q t)*a+resistance d (q t) (h t)) -
        (shellDrag d (q t) (h t)+shellLiquid d (q t) (h t)+shellSolid d (q t) (h t))) t := by
  have hL := hd.hL
  have hA := hd.hA
  have hm : 0 < q t+2*d.L := by positivity
  have ho : 0 < q t+2*(d.L+d.A) := by positivity
  have hu' := (hu.add_const (2*d.L)).log hm.ne'
  have hv' := (hu.add_const (2*(d.L+d.A))).log ho.ne'
  have hM := (((hu'.sub (hu.log hq.ne')).const_mul (d.ρl/2))).add
    ((hv'.sub hu').const_mul (d.ρs/2))
  have hK := (hM.mul (hv.pow 2)).div_const 2
  have hW := ((hu.sub_const (d.b^2)).const_mul (d.G/4)).mul
    ((hv'.sub hu').const_sub (Real.log (d.b^2+2*(d.L+d.A))-Real.log (d.b^2+2*d.L)))
  refine (hK.add hW).congr_deriv ?_
  simp only [loadMass,resistance,loadBand,loadSpring,shellDrag,shellLiquid,shellSolid,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,div_eq_mul_inv]
  ring

end Kasumi.FreeBoundary.Medium.Annulus

#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_log_antitone
#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_positive
#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_inertia
#print axioms Kasumi.FreeBoundary.Medium.Annulus.shell_rate
