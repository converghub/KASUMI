import medium_tail_flat
import medium_tail_series
import medium_tail_factorial
import medium_gc_exterior
import medium_tail_projection

/-! A longitudinal stretch and a transverse shear with a countable
analytic profile. Inversion needs only the sign of the stretch, even
when the profile and its slope are large outside the reference body. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Global Set
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {e : ℕ → H} (he : Orthonormal ℝ e)

omit [CompleteSpace H] in
theorem shear_orth (he : Orthonormal ℝ e) : Orthonormal ℝ (fun n : ℕ => e (n+2)) :=
  he.comp (fun n : ℕ => n+2) (fun _ _ h => Nat.add_right_cancel h)

def profile (e : ℕ → H) (i : Axis) (s : ℝ) : H :=
  if i = 0 then s • e 0 else if i = 1 then s • e 1 + series (fun n => e (n+2)) s else 0

def slope (e : ℕ → H) (i : Axis) (s : ℝ) : H :=
  if i = 0 then e 0 else if i = 1 then e 1 + seriesGrad (fun n => e (n+2)) s else 0

def shearSeries (he : Orthonormal ℝ e) : Kernel H where
  e i x := profile e i (x 0)
  smooth i := by
    have hc : ContDiff ℝ 2 (profile e i) := by
      unfold profile
      by_cases hi : i = 0
      · simp only [if_pos hi]
        exact contDiff_id.smul contDiff_const
      by_cases hj : i = 1
      · simp only [if_neg hi,if_pos hj]
        exact (contDiff_id.smul contDiff_const).add (series_smooth (shear_orth he))
      · simp only [if_neg hi,if_neg hj]
        exact contDiff_const
    exact hc.comp (contDiff_apply ℝ ℝ (0 : Axis))

include he in
theorem profile_deriv (i : Axis) (s : ℝ) : HasDerivAt (profile e i) (slope e i s) s := by
  unfold profile
  by_cases hi : i = 0
  · simpa [slope,hi] using (hasDerivAt_id' s).smul_const (e 0)
  by_cases hj : i = 1
  · simpa [slope,hi,hj] using
      ((hasDerivAt_id' s).smul_const (e 1)).add (series_deriv (shear_orth he) s)
  · simpa [slope,hi,hj] using (hasDerivAt_const s (0 : H))

theorem shear_basis (x : Vec) (i j : Axis) :
    basis (shearSeries he) x i j = if j = 0 then slope e i (x 0) else 0 := by
  have hd := (profile_deriv he i (x 0)).hasFDerivAt.comp
    (f := fun y : Vec => y 0) x (hasFDerivAt_apply (𝕜 := ℝ) 0 x)
  change fderiv ℝ (profile e i ∘ (fun y : Vec => y 0)) x _ = _
  rw [hd.fderiv]
  by_cases hj : j = 0 <;> simp [hj,Ne.symm,Pi.single_apply]

theorem shear_volume (q : H) (x : Vec) : vol (shearSeries he) q x = 1 + ⟪e 0,q⟫ := by
  simp [vol,jac,Matrix.det_fin_three,matrix,eye,grad,shear_basis,slope]

theorem shear_uniform (b : Body) : UniformVolume (shearSeries he) b := by
  intro q x _ y _
  rw [shear_volume,shear_volume]

theorem shear_inverse {b : Body} (hb : b.region.Nonempty) : InvertibleOnGood (shearSeries he) b := by
  intro q hq
  obtain ⟨z,hz⟩ := hb
  have ha := hq z hz
  rw [shear_volume] at ha
  have first (x : Vec) : place (shearSeries he) q x 0 = (1 + ⟪e 0,q⟫) * x 0 := by
    simp [place,displ,shearSeries,profile,real_inner_smul_left]
    ring
  refine ⟨⟨?_,?_⟩,fun p => by rw [shear_volume]; exact ha⟩
  · intro x y h
    have h0 := congrFun h 0
    rw [first,first] at h0
    have heq := mul_left_cancel₀ ha.ne' h0
    funext i
    have hi := congrFun h i
    simp only [place,Pi.add_apply,displ,shearSeries,heq] at hi
    exact add_right_cancel hi
  · intro y
    let s := y 0 / (1 + ⟪e 0,q⟫)
    let x : Vec := fun i => if i = 0 then s else y i - ⟪profile e i s,q⟫
    refine ⟨x,?_⟩
    funext i
    by_cases hi : i = 0
    · rw [hi,first,show x 0 = s by simp [x]]
      exact mul_div_cancel₀ _ ha.ne'
    · simp [place,displ,shearSeries,x,hi]

theorem shear_unseen (N : ℕ) {x : Vec} (hx : |x 0| ≤ 1) {w : H}
    (hw : Blind e (Finset.range (N+2)) w) :
    (∀ i, |displ (shearSeries he) w x i| ≤ 2 / ((N+2).factorial:ℝ) * ‖w‖) ∧
    (∀ i j, |grad (shearSeries he) w x i j| ≤ 2 / ((N+1).factorial:ℝ) * ‖w‖) := by
  have h0 := hw 0 (Finset.mem_range.mpr (by omega))
  have h1 := hw 1 (Finset.mem_range.mpr (by omega))
  have hs : ∀ n < N, ⟪e (n+2),w⟫ = 0 := fun n hn => hw _ (Finset.mem_range.mpr (by omega))
  constructor
  · intro i
    by_cases hi : i = 1
    · simpa [displ,shearSeries,profile,hi,inner_add_left,real_inner_smul_left,h1] using
        series_unseen (shear_orth he) N hx hs
    · by_cases hz : i = 0 <;>
        simp [displ,shearSeries,profile,hi,hz,real_inner_smul_left,h0] <;> positivity
  · intro i j
    by_cases hj : j = 0
    · by_cases hi : i = 1
      · simpa [grad,shear_basis,slope,hj,hi,inner_add_left,h1] using
          seriesGrad_unseen (shear_orth he) N hx hs
      · by_cases hz : i = 0 <;> simp [grad,shear_basis,slope,hj,hi,hz,h0] <;> positivity
    · simp [grad,shear_basis,hj]
      positivity

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_orth
#print axioms Kasumi.FreeBoundary.Medium.Tail.profile_deriv
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_basis
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_volume
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_uniform
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_inverse
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_unseen
