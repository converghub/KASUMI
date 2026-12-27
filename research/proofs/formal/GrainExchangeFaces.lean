import GrainExchangeStencil

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! Directional incidence allows walls, one-cell directions, and cells of
unequal mass. For MAC, a cell gives weight one half to each side of each
axis, including a stationary exterior face. -/

structure Faces (C F : Type*) [Fintype F] where
  dir : F → Axis
  share : C → F → ℝ
  free : F → Bool
  nonneg : ∀ i f, 0 ≤ share i f
  sum_axis : ∀ i d, (∑ f, if dir f=d then share i f else 0) = 1
  used : ∀ f, ∃ i, 0 < share i f

variable {C F : Type*} [Fintype F] (a : Faces C F)

def cellVelocity (u : F → ℝ) (i : C) :=
  ∑ f, (a.share i f * u f) • unit (a.dir f)

theorem count_axes (i : C) (t : Axis → ℝ) :
    (∑ f, a.share i f * t (a.dir f)) = ∑ d, t d := by
  have h (f : F) : a.share i f * t (a.dir f) =
      ∑ d, (if a.dir f=d then a.share i f else 0)*t d := by simp [ite_mul]
  simp only [h]
  rw [sum_comm]
  simp only [← sum_mul,a.sum_axis,one_mul]

theorem axis_aggregate (i : C) (x : V) :
    (∑ f, (a.share i f*x (a.dir f)) • unit (a.dir f)) = x := by
  funext d
  have h := count_axes a i (fun k => x k * unit k d)
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,h]
  simp [unit,mul_ite]

theorem constant_faces (i : C) (v : V) :
    cellVelocity a (fun f => v (a.dir f)) i = v := axis_aggregate a i v

variable [Fintype C] (ρ : C → ℝ)
def faceMass (f : F) := ∑ i, a.share i f * ρ i
def facePull (p : C → V) (f : F) := ∑ i, a.share i f * p i (a.dir f)
def axisLift (u : F → ℝ) (f : F) := u f • unit (a.dir f)

theorem face_positive (hρ : ∀ i, 0 < ρ i) (f : F) : 0 < faceMass a ρ f := by
  obtain ⟨i,hi⟩ := a.used f
  exact sum_pos' (fun j _ => mul_nonneg (a.nonneg j f) (hρ j).le)
    ⟨i,mem_univ _,mul_pos hi (hρ i)⟩

theorem face_partition (d : Axis) :
    (∑ f, if a.dir f=d then faceMass a ρ f else 0) = ∑ i, ρ i := by
  have h := fun i => count_axes a i (fun k => if k=d then ρ i else 0)
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true] at h
  have t (f : F) : (if a.dir f = d then faceMass a ρ f else 0) =
      ∑ i, if a.dir f=d then a.share i f * ρ i else 0 := by
    by_cases hf : a.dir f=d <;> simp [faceMass,hf]
  simp only [t]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => h i

theorem face_linear (p : C → V) :
    (∑ f, axisLift a (facePull a p) f) = ∑ i, p i := by
  simp only [axisLift,facePull,sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => axis_aggregate _ _ _

theorem face_work (p : C → V) (u : F → ℝ) :
    (∑ f, u f * facePull a p f) = ∑ i, dot (cellVelocity a u i) (p i) := by
  simp only [facePull,cellVelocity,mul_sum,sum_dot,dot_smul,dot_axis]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun f _ => by ring

def FaceAligned (x : C → V) (y : F → V) :=
  ∀ i f, 0 < a.share i f → ∃ t : ℝ, y f = x i + t • unit (a.dir f)

theorem face_angular (x : C → V) (y : F → V) (h : FaceAligned a x y) (p : C → V) :
    (∑ f, cross (y f) (axisLift a (facePull a p) f)) =
      ∑ i, cross (x i) (p i) := by
  simp only [axisLift,facePull,sum_smul,cross_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  conv_rhs => rw [← axis_aggregate a i (p i),cross_sum]
  refine sum_congr rfl ?_
  intro f _
  rcases (a.nonneg i f).eq_or_lt with hz|hp
  · simp [← hz,cross,funext_iff]
  obtain ⟨t,ht⟩ := h i f hp
  rw [ht,cross_la,cross_ls,cross_rs (unit _) (unit _),cross_self,smul_zero,smul_zero,add_zero]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.count_axes
#print axioms Kasumi.GrainExchange.axis_aggregate
#print axioms Kasumi.GrainExchange.constant_faces
#print axioms Kasumi.GrainExchange.face_positive
#print axioms Kasumi.GrainExchange.face_partition
#print axioms Kasumi.GrainExchange.face_linear
#print axioms Kasumi.GrainExchange.face_work
#print axioms Kasumi.GrainExchange.face_angular
