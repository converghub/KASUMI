import BandPivotDirection
import BandPivotRegular

/-! The right factor is singular exactly at β = -l w.
This pathology is distinct from a failure to define the scalar pivot. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {l : V →ₗ[ℝ] ℝ} {z w b : V} {β c c₀ : ℝ}
variable {P : Scheme V}
variable (hs : Split P.S P.C A D T) (hb : Base A P.H P.m z) (he : project P.m z (A P.e)=0)
    (hr : ∀ v, project P.m z (A v)=0 → ∃ t : ℝ, v=t•P.e)
    (hl : P.pinnedAt l) (hw : P.C w=P.e) (hd : P.pivot β≠0)
    (hα : P.alpha≠0)

def Scheme.theta (P : Scheme V) (β k : ℝ) := P.alpha*(β+k)/P.pivot β

include hs hb hr hl hw hd in
theorem ratio :
    1+P.g D (T w)/P.pivot β=P.theta β (l w) := by
  rw [coupling hs hb hr hl hw,Scheme.theta]
  field_simp
  rw [Scheme.pivot]
  ring

include hs hb hr hl hw hd hα in
theorem axis_image : P.R D T β (T w)=P.theta β (l w)•P.axis T := by
  rw [rank_one hd hα,common_axis hs hb hr hl hw hα,←ratio hs hb hr hl hw hd,
    add_smul,one_smul]

include hs hb hr hl hw hd hα in
theorem remove_rank_one (hk : β+l w≠0) (y : W) :
    P.R D T β (y-(P.g D y/(P.alpha*(β+l w)))•T w)=P.scaled D T y := by
  rw [map_sub,map_smul,axis_image hs hb hr hl hw hd hα,rank_one hd hα,
    smul_smul,Scheme.theta,←mul_div_assoc,div_mul_cancel₀ _ (mul_ne_zero hα hk),
    add_sub_cancel_right]

include hs hb hr hl hw hd hα in
theorem singular_at (hk : β+l w=0) :
    T w≠0 ∧ P.R D T β (T w)=0 := by
  have ht : P.theta β (l w)=0 := by rw [Scheme.theta,hk,mul_zero,zero_div]
  constructor
  · intro h
    have hx := ratio hs hb hr hl hw hd
    rw [h,map_zero,zero_div,add_zero,ht] at hx
    exact one_ne_zero hx
  rw [axis_image hs hb hr hl hw hd hα,ht,zero_smul]

include hs hb he hr hl hw hd hα in
theorem regular_iff (hS : Function.Injective P.S) (hC : Function.Injective P.C) :
    Function.Injective (P.R D T β) ↔ β+l w≠0 := by
  refine ⟨fun hin hk => ?_,regular hs hb he hl hw hd hS hC⟩
  obtain ⟨hn,hz⟩ := singular_at hs hb hr hl hw hd hα hk
  exact hn (hin (hz.trans (map_zero _).symm))

include hs hb he hr hl hw hd hα in
theorem solvable_iff [FiniteDimensional ℝ W] (hS : Function.Injective P.S)
    (hC : Function.Injective P.C) :
    Function.Surjective (P.R D T β) ↔ β+l w≠0 := by
  rw [←LinearMap.injective_iff_surjective,regular_iff hs hb he hr hl hw hd hα hS hC]

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.ratio
#print axioms Kasumi.BandPivot.axis_image
#print axioms Kasumi.BandPivot.remove_rank_one
#print axioms Kasumi.BandPivot.singular_at
#print axioms Kasumi.BandPivot.regular_iff
#print axioms Kasumi.BandPivot.solvable_iff
