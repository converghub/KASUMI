import PressureWorkFluxSplit

/-! A quadratic upper bound for the stored face error alone. D,H,T,Y bound squared norms. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u f h : Vec E} {p q t : Vec V}
  (cert : Valid g p f h t) (hq : Solves g u q)

variable {D H T Y C b : ℝ}
  (hd : sqN (R g) (defect g u p f) ≤ D) (hh : sqN (R g) h ≤ H)
  (ht : sqN g.s t ≤ T)
  (hy : sqN (R g) (defect g u p f)+sqN g.s (shift g t h 1) ≤ Y)
  (hc : C ≤ sqN (R g) h + ∑ i, (B g h i)^2/g.s i)
  (hr : CanAbsorb g (B g h))
  (hb : b ∈ Set.Icc (0:ℝ) 1)

include hr in
theorem shift_cost (b : ℝ) :
    sqN g.s (shift g t h b) = parabola (sqN g.s t) (sqN g.s (shift g t h 1))
      (∑ i, (B g h i)^2/g.s i) b := by
  have he : shift g t h b = convex b t (shift g t h 1) := by
    rw [convex,shift,shift]
    module
  rw [he,sq_convex,sq_flip,sq_reaction g (shift g t h 1-t),parabola]
  rw [show shift g t h 1-t=absorb g (B g h) by simp [shift],(absorb_iff ..).mp hr]

include hh hc in
theorem distance_cell :
    max 0 (C-H) ≤ ∑ i, (B g h i)^2/g.s i :=
  max_le (sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (g.nn i))) (by linarith)

include cert hq hd hh ht hy hc hr hb
theorem direct_blend :
    sqN (R g) (f-corrected g u q) ≤
      parabola (D+H+T/2) ((D+Y)/2) (H+max 0 (C-H)/2) b := by
  have ha := face_squared g (routable g hr b cert) hq
  rw [route,sq_scale,shift_cost g hr,parabola] at ha
  rw [parabola]
  have hb' := sub_nonneg.mpr hb.2
  have hmid := mul_le_mul_of_nonneg_left (distance_cell g hh hc) (mul_nonneg hb.1 hb')
  have h₁ := mul_le_mul_of_nonneg_left hh (sq_nonneg (1-b))
  have h₂ := mul_le_mul_of_nonneg_left ht hb'
  have h₃ := mul_le_mul_of_nonneg_left hy hb.1
  have h₄ := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2-b by linarith only [hb.2])
  linarith only [ha,hmid,h₁,h₂,h₃,h₄]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.shift_cost
#print axioms Kasumi.PressureWork.distance_cell
#print axioms Kasumi.PressureWork.direct_blend
