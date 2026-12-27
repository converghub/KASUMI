import PressureWorkReaction

/-! Two independent blending parameters can be used to bound pressure and stored flux. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u f h : Vec E} {p q t : Vec V}
  (cert : Valid g p f h t) (hq : Solves g u q)

def shape (U V C H b : ℝ) := (1-b)*H+Real.sqrt (parabola U V C b)

include cert hq in
theorem inexpensive :
    2 * len (R g) (f-corrected g u q) ≤ len (R g) (defect g u p f) +
      len (R g) h + Real.sqrt (cost g u p f h t) := by
  have ho := (abs_le.mp (face_range g cert hq 0)).2
  rw [center_origin,radius_origin] at ho
  linarith only [ho,triangle (defect g u p f) h (R_nn g)]

variable {x y : Joint V E} (hx : Carries g u p x) (hy : Carries g u p y)
  {U W₁ C H K D b : ℝ} (hu : square g x ≤ U) (hv : square g y ≤ W₁)
  (hc : C ≤ square g (x-y)) (hb : b ∈ Set.Icc (0:ℝ) 1)
  (hd : len (R g) (defect g u p f) ≤ D)
  (hh : len (R g) (x.1 + defect g u p f) ≤ H)
  (hk : len (R g) (y.1 + defect g u p f) ≤ K)

omit [Fintype V] in
include hb hh hk in
theorem face_mix :
    len (R g) ((convex b x y).1 + defect g u p f) ≤ (1-b)*H + b*K := by
  have h₀ := sub_nonneg.mpr hb.2
  rw [convex,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,
    show (1-b) • x.1+b • y.1+defect g u p f =
      (1-b) • (x.1 + defect g u p f)+b • (y.1 + defect g u p f) by module]
  refine (triangle _ _ (R_nn g)).trans ?_
  rw [norm_scale,norm_scale,abs_of_nonneg h₀,abs_of_nonneg hb.1]
  exact add_le_add (mul_le_mul_of_nonneg_left hh h₀) (mul_le_mul_of_nonneg_left hk hb.1)

include hq hx hy hu hv hc hb hd hh hk in
theorem blended_flux :
    2*len (R g) (f-corrected g u q) ≤ D+K+shape U W₁ C (H-K) b := by
  let z := convex b x y
  let a := z.1 + defect g u p f
  have he : correction g u p f a z.2 = z := by simp [a,correction]
  have hv' : Valid g p f a z.2 := (valid_iff g u p f a z.2).mpr
    (he.symm ▸ (carries_blend g hx hy b) : Carries g u p _)
  have hm := inexpensive g hv' hq
  rw [cost_eq,he] at hm
  have hr : len (R g) a ≤ (1-b)*H+b*K := face_mix g hb hh hk
  have hs : Real.sqrt (square g z) ≤ Real.sqrt (parabola U W₁ C b) :=
    Real.sqrt_le_sqrt (blend_cost g hu hv hc hb)
  rw [shape]
  linarith only [hm,hr,hs,hd]

include cert hq in
theorem route_flux (h₀ : CanAbsorb g (B g h))
    (hun : cost g u p f h t ≤ U) (hvn : cost g u p f 0 (shift g t h 1) ≤ W₁)
    (hcn : C ≤ sqN (R g) h + ∑ i, (B g h i)^2/g.s i)
    (hdn : len (R g) (defect g u p f) ≤ D) (hhn : len (R g) h ≤ H)
    (hbn : b ∈ Set.Icc (0:ℝ) 1) :
    2*len (R g) (f-corrected g u q) ≤ D+shape U W₁ C H b := by
  have hn := routable g h₀ 1 cert
  simp only [route,sub_self,zero_smul] at hn
  rw [cost_eq] at hun hvn
  rw [←separation (u:=u) (p:=p) (f:=f) (t:=t) g h₀] at hcn
  have hh₀ : len (R g) ((correction g u p f h t).1+defect g u p f) ≤ H :=
    by simpa [correction] using hhn
  have hk₀ : len (R g) ((correction g u p f 0 (shift g t h 1)).1+defect g u p f) ≤ 0 :=
    by simp [correction,len,sq_origin]
  simpa using blended_flux g hq ((valid_iff ..).mp cert) ((valid_iff ..).mp hn)
    hun hvn hcn hbn hdn hh₀ hk₀

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.inexpensive
#print axioms Kasumi.PressureWork.face_mix
#print axioms Kasumi.PressureWork.blended_flux
#print axioms Kasumi.PressureWork.route_flux
