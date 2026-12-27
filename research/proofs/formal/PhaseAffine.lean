import Remap

/-!
Finite observations. A scalar field on phase labels is affine in the
observables iff every balanced contrast annihilates it. Labels and
coordinates are independent finite types. No rank hypothesis.
-/
noncomputable section
namespace Kasumi.PhaseAffine
open Finset

variable {I A : Type*} [Fintype I] [Fintype A]
def dot (x y : I → ℝ) := ∑ i, x i * y i
def balanced (v : I → A → ℝ) (c : I → ℝ) : Prop :=
  (∑ i, c i) = 0 ∧ ∀ a, dot c (fun i => v i a) = 0
def affine (v : I → A → ℝ) (y : I → ℝ) : Prop :=
  ∃ d : ℝ, ∃ w : A → ℝ, ∀ i, y i = d + dot w (v i)

def lift (v : I → A → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ × (A → ℝ) where
  toFun x := (∑ i, x i, fun a => dot x (fun i => v i a))
  map_add' x y := by
    ext <;> simp [dot,add_mul,sum_add_distrib]
  map_smul' t x := by
    ext <;> simp [dot,mul_sum,mul_assoc]

def pairing (z : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := dot x z
  map_add' x y := by simp [dot,add_mul,sum_add_distrib]
  map_smul' t x := by simp [dot,mul_sum,mul_assoc]

theorem factor {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (g : V →ₗ[ℝ] ℝ)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ L : W →ₗ[ℝ] ℝ, ∀ x, g x = L (f x) := by
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨L,hL⟩ := (g.comp u).exists_extend
  refine ⟨L,fun x => ?_⟩
  have he := LinearMap.congr_fun hu (f.rangeRestrict x)
  have hf : f (u (f.rangeRestrict x)) = f x := congrArg Subtype.val he
  have hg := h (x-u (f.rangeRestrict x)) (by rw [map_sub,hf,sub_self])
  rw [map_sub,sub_eq_zero] at hg
  exact hg.trans (LinearMap.congr_fun hL (f.rangeRestrict x)).symm

theorem coordinates (L : ℝ × (A → ℝ) →ₗ[ℝ] ℝ) :
    ∃ d : ℝ, ∃ w : A → ℝ, ∀ y, L (1,y) = d + dot w y := by
  classical
  let e := fun a b : A => if a = b then (1:ℝ) else 0
  refine ⟨L (1,0),fun a => L (0,e a),fun y => ?_⟩
  have dec : ((1:ℝ),y) = ((1:ℝ),(0:A → ℝ)) + ∑ a, y a • ((0:ℝ), e a) := by
    ext b <;> simp [e,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]
  rw [dec,map_add,map_sum]
  simp only [map_smul,smul_eq_mul,dot,mul_comm]

theorem dual (v : I → A → ℝ) (z : I → ℝ) :
    affine v z ↔ ∀ c, balanced v c → dot c z = 0 := by
  classical
  constructor
  · rintro ⟨d,w,hw⟩ c ⟨hs,hv⟩
    unfold dot
    simp only [hw,dot,mul_add,sum_add_distrib,←sum_mul,hs,zero_mul,zero_add,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun a _ => by
      have ht := hv a
      unfold dot at ht
      simp_rw [mul_left_comm (c _) (w a)]
      rw [←mul_sum,ht,mul_zero]
  intro h
  have hh (x : I → ℝ) (hx : lift v x = 0) : pairing z x = 0 :=
    h x ⟨congrArg Prod.fst hx,fun a => congrFun (congrArg Prod.snd hx) a⟩
  obtain ⟨L,hL⟩ := factor (lift v) (pairing z) hh
  obtain ⟨d,w,hw⟩ := coordinates L
  refine ⟨d,w,fun i => ?_⟩
  let e := fun j => if i=j then (1:ℝ) else 0
  have he : lift v e = (1,v i) := by
    ext <;> simp [lift,dot,e]
  have hf : pairing z e = z i := by simp [pairing,e,dot]
  rw [←hf,hL,he,hw]

/-- If neither observable is affine, one contrast sees both. -/
theorem common {v : I → A → ℝ} {x y : I → ℝ}
    (hx : ¬ affine v x) (hy : ¬ affine v y) :
    ∃ c, balanced v c ∧ dot c x ≠ 0 ∧ dot c y ≠ 0 := by
  rw [dual] at hx hy
  push_neg at hx hy
  obtain ⟨a,⟨ha,ha'⟩,ax⟩ := hx
  obtain ⟨b,⟨hb,hb'⟩,by'⟩ := hy
  by_cases ay : dot a y = 0
  · by_cases bx : dot b x = 0
    · have hadd (z : I → ℝ) : dot (a+b) z = dot a z + dot b z := by
        simp [dot,add_mul,sum_add_distrib]
      exact ⟨a+b,⟨by simp [sum_add_distrib,ha,hb],fun d => by rw [hadd,ha',hb',zero_add]⟩,
        by rwa [hadd,bx,add_zero], by rwa [hadd,ay,zero_add]⟩
    exact ⟨b,⟨hb,hb'⟩,bx,by'⟩
  exact ⟨a,⟨ha,ha'⟩,ax,ay⟩

end Kasumi.PhaseAffine
#print axioms Kasumi.PhaseAffine.factor
#print axioms Kasumi.PhaseAffine.coordinates
#print axioms Kasumi.PhaseAffine.dual
#print axioms Kasumi.PhaseAffine.common
