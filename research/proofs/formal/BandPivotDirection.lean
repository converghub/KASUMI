import BandPivotLinear

/-! A single interface direction controls every choice of pivot.
It is available by applying T once to a preimage w of the constant. -/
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

include hb hr hl in
theorem pinned_inverse (v : V) : P.H (A v) = v-l v•P.e := by
  obtain ⟨t,ht⟩ := hr (v-P.H (A v)) (by rw [map_sub,map_sub,hb,sub_self])
  have hu := congrArg l ht
  rw [map_sub,hl.2,sub_zero,map_smul,hl.1,smul_eq_mul,mul_one] at hu
  rw [hu,←ht,sub_sub_cancel]

include hw in
theorem total_w : P.eta w=P.mass := by
  simp only [Scheme.eta,LinearMap.comp_apply,hw,Scheme.mass,Scheme.chi]

include hs hb hr hl hw in
theorem pinned_direction :
    P.H (D (T w))=P.h-w+l w•P.e := by
  have ho : D (T w)=P.chi-A w := by rw [Scheme.chi,←hw,hs,add_sub_cancel_left]
  rw [ho,map_sub,pinned_inverse hb hr hl,Scheme.h]
  abel

include hs hb hr hl hw in
theorem coupling :
    P.g D (T w)=P.alpha*l w-P.d := by
  change P.eta (P.H (D (T w)))=_
  rw [pinned_direction hs hb hr hl hw,map_add,map_sub,map_smul,total_w hw,
    smul_eq_mul,Scheme.d,Scheme.alpha]
  ring

def Scheme.axis (P : Scheme V) (T : V →ₗ[ℝ] W) :=
  T (P.h+(P.d/P.alpha)•P.e)

include hs hb hr hl hw hα in
theorem common_axis :
    P.scaled D T (T w)=P.axis T := by
  change T w+T (lift P.H P.eta P.e (D (T w)))=_
  rw [lift_eq]
  change T w+T (P.H (D (T w))-(P.g D (T w)/P.alpha)•P.e)=_
  rw [coupling hs hb hr hl hw,pinned_direction hs hb hr hl hw,Scheme.axis,
    ←map_add,sub_div,mul_div_cancel_left₀ _ hα]
  congr 1
  module

include hα hd in
theorem homogeneous (v : V) :
    P.K β v=P.M v + (P.eta (P.H v)/P.pivot β)•(P.h+(P.d/P.alpha)•P.e) := by
  have hmul : P.eta (P.H v)/P.alpha =
      (P.eta (P.H v)/P.pivot β)*(β+P.d/P.alpha) := by
    field_simp
    rw [Scheme.pivot]
    ring
  rw [apply_K,Scheme.aux,Scheme.M,lift_eq]
  change _ = P.H v - (P.eta (P.H v)/P.alpha)•P.e + _
  rw [hmul]
  module

include hα hd in
theorem rank_one (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (y : W) :
    P.R D T β y=P.scaled D T y + (P.g D y/P.pivot β)•P.axis T := by
  change y+T (P.K β (D y))=y+T (P.M (D y))+_
  rw [homogeneous hd hα,map_add,map_smul,←add_assoc]
  rfl

include hs hb hr hl hw hα hd in
theorem factor (y : W) :
    P.R D T β y=P.scaled D T (y+(P.g D y/P.pivot β)•T w) := by
  rw [map_add,map_smul,common_axis hs hb hr hl hw hα,rank_one hd hα]

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.pinned_inverse
#print axioms Kasumi.BandPivot.total_w
#print axioms Kasumi.BandPivot.pinned_direction
#print axioms Kasumi.BandPivot.coupling
#print axioms Kasumi.BandPivot.common_axis
#print axioms Kasumi.BandPivot.homogeneous
#print axioms Kasumi.BandPivot.rank_one
#print axioms Kasumi.BandPivot.factor
