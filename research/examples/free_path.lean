import free_profile

/-! Recovery of the path from zero discrepancy in the moving frame.
The profile is constant along the recovered particle trajectory. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion.Flow
open Coupled hiding elastic
open Set

variable {m : Motion} {d : Drift} {b : Body} {c T t : ℝ}

theorem frame_rate (h : m.Flow b d c T) (ht : t ∈ Icc 0 T) (hp : 0 < dilation c t)
    {x : Vec} (hx : x ∈ b.region) :
    HasDerivAt (fun s => m.Y c s x) ((dilation c t ^ 2)⁻¹ • m.Z c t x) t := by
  refine (((dilation_rate c t).inv hp.ne').smul ((h.regular t ht).kinematic x hx)).congr_deriv ?_
  funext i
  simp only [Z,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem fixed_value {f : ℝ → Vec} (hd : ∀ s ∈ Icc 0 t, HasDerivAt f 0 s)
    {u : ℝ} (hu : u ∈ Icc 0 t) : f u = f 0 := by
  have h (s) (hs : s ∈ Icc 0 t) : HasDerivAt f (rate 0 s • f s) s := by
    simpa [rate] using hd s hs
  simpa [dilation] using follow (fun _ _ => by simp [dilation]) h hu

theorem trace_path (h : m.Flow b d c T) (ht : t ∈ Icc 0 T) (hp : 0 < dilation c t)
    (hv : ∀ s ∈ Icc 0 t, ∀ x ∈ b.region, m.Z c s x = d.U (m.Y c s x))
    {x : Vec} (hx : x ∈ b.region) :
    m.pos t x = (d.flight c).pos t x ∧ m.vel t x = d.launch c x := by
  have hy (s) (hs : s ∈ Icc 0 t) : HasDerivAt (fun r => m.Y c r x)
      ((dilation c s ^ 2)⁻¹ • d.U (m.Y c s x)) s := by
    rw [← hv s hs x hx]
    exact h.frame_rate ⟨hs.1,hs.2.trans ht.2⟩ (positive_before hp hs) hx
  have hf (s) (hs : s ∈ Icc 0 t) : HasDerivAt (fun r => d.U (m.Y c r x)) 0 s := by
    refine ((d.smooth.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s (hy s hs)).congr_deriv ?_
    rw [map_smul,d.along,smul_zero]
  have he (s) (hs : s ∈ Icc 0 t) : d.U (m.Y c s x) = d.U x := by
    simpa [Y,h.start x hx,dilation] using fixed_value hf hs
  have hg (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun r => m.Y c r x - (r / dilation c r) • d.U x) 0 s := by
    have hd : HasDerivAt (fun r => r / dilation c r) ((dilation c s ^ 2)⁻¹) s := by
      refine ((hasDerivAt_id' s).div (dilation_rate c s) (positive_before hp hs).ne').congr_deriv ?_
      rw [show 1 * dilation c s - s * c = 1 by unfold dilation; ring, one_div]
    refine ((hy s hs).sub (hd.smul_const (d.U x))).congr_deriv ?_
    rw [he s hs,sub_self]
  have hi := right_mem_Icc.mpr ht.1
  have hyx : m.Y c t x - (t / dilation c t) • d.U x = x := by
    simpa [Y,dilation,h.start x hx] using fixed_value hg hi
  have hpos : m.pos t x = dilation c t • x + t • d.U x := by
    have hh := congrArg (fun z => dilation c t • z) (sub_eq_iff_eq_add.mp hyx)
    simpa only [Y,smul_inv_smul₀ hp.ne',smul_add,smul_smul,mul_div_cancel₀ _ hp.ne'] using hh
  refine ⟨hpos,?_⟩
  have hz := (hv t hi x hx).trans (he t hi)
  rw [Z,hpos] at hz
  funext i
  have hi' := congrFun hz i
  simp only [Drift.launch,dilation,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi' ⊢
  apply mul_left_cancel₀ hp.ne'
  unfold dilation
  linarith only [hi']

end Kasumi.FreeBoundary.Motion.Flow
end
#print axioms Kasumi.FreeBoundary.Motion.Flow.frame_rate
#print axioms Kasumi.FreeBoundary.Motion.Flow.fixed_value
#print axioms Kasumi.FreeBoundary.Motion.Flow.trace_path
