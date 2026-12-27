import PressureExactTwins

/-! The real semidefinite form controls both real and imaginary parts of any distinct critical specialization. Their two nonnegative defects sum to zero. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork

variable {V : Type*} [Fintype V]

def symmetricMap (L : Vec V →ₗ[ℝ] Vec V) :=
  ∀ u v, dot V u (L v)=dot V v (L u)

structure PositiveForm (L : Vec V →ₗ[ℝ] Vec V) : Prop where
  symm : symmetricMap L
  nonneg : ∀ z, 0 ≤ dot V z (L z)
  radical : ∀ z, dot V z (L z)=0 → L z=0

structure Critical (L D : Vec V →ₗ[ℝ] Vec V) (x c d : ℝ) (r z : Vec V) : Prop where
  solved : L z=r
  contact : dot V z r=c-x*d
  stationary : dot V z (D z)=d

structure Transported (L D : Vec V →ₗ[ℝ] Vec V) (x c d a b : ℝ)
    (r u v : Vec V) : Prop where
  real_eq : L u+(a-x) • D u-b • D v=r
  imag_eq : L v+(a-x) • D v+b • D u=0
  real_work : dot V u r=c-a*d
  imag_work : dot V v r=-(b*d)
  stationary : dot V u (D u)-dot V v (D v)=d
  real_only : b=0 → v=0

variable {L D : Vec V →ₗ[ℝ] Vec V} {x c d a b : ℝ} {r z u v : Vec V}
  (hl : PositiveForm L) (hd : symmetricMap D)
  (hc : Critical L D x c d r z) (ht : Transported L D x c d a b r u v)

include hl hd ht

theorem conjugate_energy : dot V u (D u)+dot V v (D v)=d := by
  by_cases hb : b=0
  · have he := ht.stationary
    rw [ht.real_only hb,map_zero,LinearMap.zero_apply,sub_zero] at he
    rw [ht.real_only hb,map_zero,LinearMap.zero_apply,add_zero,he]
  have he := congrArg (dot V v) ht.real_eq
  have hi := congrArg (dot V u) ht.imag_eq
  simp only [map_sub,map_add,map_smul,smul_eq_mul,map_zero,hl.symm v u,hd v u] at he hi
  apply mul_left_cancel₀ hb
  linarith only [he,hi,ht.imag_work]

include hc

theorem complex_defect : dot V (u-z) (L (u-z))+dot V v (L v)=0 := by
  have he := congrArg (dot V u) ht.real_eq
  have hi := congrArg (dot V v) ht.imag_eq
  simp only [map_sub,map_add,map_smul,smul_eq_mul,map_zero,hd v u] at he hi
  rw [map_sub L,hc.solved,map_sub (dot V),LinearMap.sub_apply,
    map_sub (dot V u),map_sub (dot V z),hl.symm z u,hc.solved]
  have hv := congrArg ((a-x) * ·) (conjugate_energy hl hd ht)
  simp only [mul_add,sub_mul] at he hi hv
  linarith only [he,hi,hv,ht.real_work,hc.contact]

theorem null_defect : L u=r ∧ L v=0 := by
  have hh := complex_defect hl hd hc ht
  have hs := hl.nonneg (u-z)
  have hv := hl.nonneg v
  have he := hl.radical (u-z) (by linarith only [hh,hv,hs])
  rw [map_sub,sub_eq_zero,hc.solved] at he
  exact ⟨he,hl.radical v (by linarith only [hh,hv,hs])⟩

theorem distinct_forces (hy : pack a b ≠ x) : D u=0 ∧ D v=0 := by
  obtain ⟨hu,hv⟩ := null_defect hl hd hc ht
  have he := ht.real_eq
  have hi := ht.imag_eq
  rw [hu,add_sub_assoc,add_eq_left] at he
  rw [hv,zero_add] at hi
  have hz (i : V) : (pack a b-(x:ℂ))*pack (D u i) (D v i)=0 := by
    apply Complex.ext
    · change (a-x)*D u i-(b-0)*D v i=0
      rw [sub_zero]
      exact congrFun he i
    · change (a-x)*D v i+(b-0)*D u i=0
      rw [sub_zero]
      exact congrFun hi i
  have hz' (i : V) := (mul_eq_zero.mp (hz i)).resolve_left (sub_ne_zero.mpr hy)
  exact ⟨funext (fun i => congrArg Complex.re (hz' i)),
    funext (fun i => congrArg Complex.im (hz' i))⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.conjugate_energy
#print axioms Kasumi.PressureExact.complex_defect
#print axioms Kasumi.PressureExact.null_defect
#print axioms Kasumi.PressureExact.distinct_forces
