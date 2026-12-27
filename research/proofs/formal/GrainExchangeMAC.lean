import GrainExchangeFaces

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! Construct the face partition from two incidences per coordinate. The
left and right slots have weight one half, including boundary slots. -/

structure Pairing (C F : Type*) where
  dir : F → Axis
  sideFace : C → Slot → F
  consistent : ∀ i q, dir (sideFace i q) = q.1
  used : ∀ f, ∃ i q, sideFace i q = f
  free : F → Bool

variable {C F : Type*} [DecidableEq F] (p : Pairing C F)
def halfShare (i : C) (f : F) := ∑ q, if p.sideFace i q = f then (1/2:ℝ) else 0

theorem half_nonneg (i : C) (f : F) : 0 ≤ halfShare p i f := by
  unfold halfShare
  refine sum_nonneg fun _ _ => ?_
  split <;> norm_num

theorem half_positive (i : C) (f : F) :
    0 < halfShare p i f ↔ ∃ q, p.sideFace i q = f := by
  constructor
  · intro h
    by_contra ht
    have hz (q) : p.sideFace i q ≠ f := fun he => ht ⟨q,he⟩
    simp [halfShare,hz] at h
  · rintro ⟨q,hq⟩
    unfold halfShare
    refine sum_pos' (fun k _ => ?_) ⟨q,mem_univ _,?_⟩
    · split <;> norm_num
    · rw [if_pos hq]
      norm_num

variable [Fintype F]

theorem half_eval (i : C) (v : F → ℝ) :
    (∑ f, halfShare p i f * v f) = ∑ q, (1/2:ℝ)*v (p.sideFace i q) := by
  simp only [halfShare,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem half_unit (i : C) (d : Axis) :
    (∑ f, if p.dir f = d then halfShare p i f else 0) = 1 := by
  have h := half_eval p i (fun f => if p.dir f=d then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero,p.consistent,Fintype.sum_prod_type,Fintype.sum_bool,
    sum_add_distrib] at h
  norm_num at h
  exact h

def mac : Faces C F where
  dir := p.dir
  share := halfShare p
  free := p.free
  nonneg := half_nonneg p
  sum_axis := half_unit p
  used := by
    intro f
    obtain ⟨i,q,hq⟩ := p.used f
    exact ⟨i,(half_positive p i f).mpr ⟨q,hq⟩⟩

theorem mac_average (u : F → ℝ) (i : C) (d : Axis) :
    cellVelocity (mac p) u i d =
      (u (p.sideFace i (d,false)) + u (p.sideFace i (d,true)))/2 := by
  have h := half_eval p i (fun f => u f * unit (p.dir f) d)
  simp only [cellVelocity,mac,sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,h,p.consistent]
  simp [Fintype.sum_prod_type,Fintype.sum_bool,unit,mul_ite,sum_add_distrib]
  ring

theorem mac_aligned (x : C → V) (y : F → V)
    (h : ∀ i q, ∃ t : ℝ, y (p.sideFace i q) = x i + t • unit q.1) :
    FaceAligned (mac p) x y := by
  intro i f hi
  obtain ⟨q,hq⟩ := (half_positive p i f).mp hi
  subst f
  change ∃ t : ℝ, _ = x i + t • unit (p.dir (p.sideFace i q))
  rw [p.consistent]
  exact h i q

variable [Fintype C]

theorem half_pair_rule [DecidableEq C] (f : F) (i j : C)
    (h : ∀ k, halfShare p k f =
      (if i=k then (1/2:ℝ) else 0) + (if j=k then (1/2:ℝ) else 0))
    (r : C → ℝ) :
    (∑ k, (mac p).share k f * r k) = (r i + r j)/2 := by
  simp [mac,h,add_mul,sum_add_distrib,ite_mul]
  ring

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.half_nonneg
#print axioms Kasumi.GrainExchange.half_positive
#print axioms Kasumi.GrainExchange.half_eval
#print axioms Kasumi.GrainExchange.half_unit
#print axioms Kasumi.GrainExchange.mac_average
#print axioms Kasumi.GrainExchange.mac_aligned
#print axioms Kasumi.GrainExchange.half_pair_rule
