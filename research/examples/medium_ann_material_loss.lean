import medium_ann_material

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

variable {b t y : ℝ}

/-- Primitive of the Darcy and viscous heating densities in the material label. -/
def thermalPart (b t α μ y : ℝ) :=
  α*(rate b t)^2*Real.log (radius b t y) - 2*μ*(rate b t)^2*(1/(radius b t y)^2)

theorem thermal_rate (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y) (α μ : ℝ) :
    HasDerivAt (thermalPart b t α μ)
      (drag b t α (radius b t y)+visc b t μ (radius b t y)) y := by
  have hr := radius_pos hb ht hy
  have h := radius_label hb ht hy
  have hi := (hasDerivAt_const y (1:ℝ)).div (h.pow 2) (pow_ne_zero 2 hr.ne')
  refine (((h.log hr.ne').const_mul (α*(rate b t)^2)).sub
    (hi.const_mul (2*μ*(rate b t)^2))).congr_deriv ?_
  norm_num [drag,visc,radial]
  field_simp
  ring

theorem radial_continuity {s : Set ℝ} (hb : 0 < b) (ht : 0 < t)
    (hy : ∀ y ∈ s, 0 ≤ y) (ρ G : ℝ) :
    ContinuousOn (fun y => ρ*accel b t (radius b t y)*radial b t (radius b t y)) s ∧
    ContinuousOn (fun y => stretch b t G (radius b t y)*(rate b t/(radius b t y)^2)) s := by
  have hr : ContinuousOn (radius b t) s :=
    fun y h => (radius_label hb ht (hy y h)).continuousAt.continuousWithinAt
  have hn (y) (h : y ∈ s) := (radius_pos hb ht (hy y h)).ne'
  have ho (y) (h : y ∈ s) : (radius b t y)^2 - offset b t ≠ 0 := by
    have hy' := hy y h
    rw [stretch_domain b t hy']
    positivity
  have h2 (y) (h : y ∈ s) := pow_ne_zero 2 (hn y h)
  have h3 (y) (h : y ∈ s) := pow_ne_zero 3 (hn y h)
  unfold accel radial stretch
  exact ⟨(continuousOn_const.mul ((continuousOn_const.div hr hn).sub
    (continuousOn_const.div (hr.pow 3) h3))).mul (continuousOn_const.div hr hn),
    (continuousOn_const.mul (((hr.pow 2).div ((hr.pow 2).sub continuousOn_const) ho).sub
      (((hr.pow 2).sub continuousOn_const).div (hr.pow 2) h2))).mul
      (continuousOn_const.div (hr.pow 2) h2)⟩

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.thermal_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radial_continuity
