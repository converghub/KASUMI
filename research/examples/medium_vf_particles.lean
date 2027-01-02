import medium_vf_currents

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
open Set Filter
open scoped Topology NNReal

/-! The interface here is materially marked within one gas. No jump in
normal traction or additional surface energy is introduced. -/

variable {M κ : ℝ} (hM : 1 < M) (hκ : 0 < κ)

abbrev Triple := ℝ × ℝ × ℝ

def deform (hM : 1 < M) (hκ : 0 < κ) (F : Profile2) (t : ℝ) (p : Triple) : Triple :=
  (position M κ (travel hM hκ p.1+t),p.2.1,p.2.2+t*F (travel hM hκ p.1) p.2.1)

def recover (hM : 1 < M) (hκ : 0 < κ) (F : Profile2) (t : ℝ) (p : Triple) : Triple :=
  (position M κ (travel hM hκ p.1-t),p.2.1,p.2.2-t*F (travel hM hκ p.1-t) p.2.1)

def field (hM : 1 < M) (hκ : 0 < κ) (F : Profile2) (t : ℝ) (p : Triple) : Triple :=
  (speed hM hκ p.1,0,axial hM hκ F t p.1 p.2.1)

include hM hκ

theorem particle (F : Profile2) (p : Triple) (t : ℝ) :
    deform hM hκ F 0 p = p ∧
    HasDerivAt (fun r => deform hM hκ F r p)
      (field hM hκ F t (deform hM hκ F t p)) t := by
  constructor
  · simp [deform,position_at]
  · have dx := (position_rate hM hκ (travel hM hκ p.1+t)).comp t
      ((hasDerivAt_id' t).const_add (travel hM hκ p.1))
    have dz := (((hasDerivAt_id' t).mul_const
      (F (travel hM hκ p.1) p.2.1)).const_add p.2.2)
    simp only [deform,field,speed,sp,axial,travel_at,add_sub_cancel_right]
    rw [mul_one] at dx
    rw [one_mul] at dz
    exact dx.prodMk ((hasDerivAt_const t p.2.1).prodMk dz)

theorem particle_unique (F : Profile2) (y : ℝ → Triple)
    (hy : ∀ t, HasDerivAt y (field hM hκ F t (y t)) t) (t : ℝ) :
    y t = deform hM hκ F t (y 0) := by
  have hc (f : ℝ → ℝ) (hf : ∀ s, HasDerivAt f 0 s) (s : ℝ) :
      f s = f 0 := is_const_of_deriv_eq_zero (fun u => (hf u).differentiableAt)
        (fun u => (hf u).deriv) s 0
  have hx (r : ℝ) : travel hM hκ (y r).1 = travel hM hκ (y 0).1 + r := by
    have hd (s : ℝ) : HasDerivAt (fun u => travel hM hκ (y u).1 - u) 0 s := by
      refine (((travel_rate hM hκ _).comp s (first_rate (hy s))).sub
        (hasDerivAt_id' s)).congr_deriv ?_
      exact sub_eq_zero.mpr (inv_mul_cancel₀ (speed_pos hM hκ _).ne')
    simpa only [sub_zero,sub_eq_iff_eq_add] using hc _ hd r
  have hh (r) : (y r).2.1 = (y 0).2.1 :=
    hc (fun s => (y s).2.1) (fun s => first_rate (second_rate (hy s))) r
  let b := F (travel hM hκ (y 0).1) (y 0).2.1
  have hz (s : ℝ) : HasDerivAt (fun u => (y u).2.2 - u*b) 0 s := by
    refine ((second_rate (second_rate (hy s))).sub ((hasDerivAt_id' s).mul_const b)).congr_deriv ?_
    simp only [field,axial,hx s,hh s,add_sub_cancel_right,one_mul,b,sub_self]
  refine Prod.ext ?_ (Prod.ext (hh t) ?_)
  · change (y t).1 = position M κ (travel hM hκ (y 0).1+t)
    rw [← hx,position_at]
  · simpa only [zero_mul,sub_zero,sub_eq_iff_eq_add] using hc _ hz t

theorem surfaces {F : Profile2} (hf : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (t : ℝ)
    (A : Set Triple) :
    Function.Bijective (deform hM hκ F t) ∧
    deform hM hκ F t '' frontier A = frontier (deform hM hκ F t '' A) := by
  have cp : Continuous (position M κ) := (chart hM hκ).continuous
  have ct : Continuous (travel hM hκ) := (chart hM hκ).symm.continuous
  have h (c : ℝ) : Continuous (fun p : Triple => F (travel hM hκ p.1 - c) p.2.1) :=
    hf.comp (((ct.comp continuous_fst).sub continuous_const).prodMk continuous_snd.fst)
  have h0 := h 0
  simp only [sub_zero] at h0
  let e : Triple ≃ₜ Triple := {
    toFun := deform hM hκ F t
    invFun := recover hM hκ F t
    left_inv := fun p => by simp [deform,recover,travel_at,position_at]
    right_inv := fun p => by simp [deform,recover,travel_at,position_at]
    continuous_toFun :=
      (cp.comp ((ct.comp continuous_fst).add continuous_const)).prodMk
        (continuous_snd.fst.prodMk (continuous_snd.snd.add (continuous_const.mul h0)))
    continuous_invFun :=
      (cp.comp ((ct.comp continuous_fst).sub continuous_const)).prodMk
        (continuous_snd.fst.prodMk (continuous_snd.snd.sub (continuous_const.mul (h t)))) }
  exact ⟨e.bijective,e.image_frontier A⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.particle
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.particle_unique
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.surfaces
