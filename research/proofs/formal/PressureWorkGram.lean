import PressureWorkGeometry
import PressureWorkKrylov

/-! A certificate dictionary and its Gram operator, allowing dependent columns and degenerate storage. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {I : Type*} [Fintype I] (x : I → Joint V E)

def synth : Vec I →ₗ[ℝ] Joint V E where
  toFun a := ∑ i, a i • x i
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' c a := by simp [smul_sum,mul_smul]

def analyze : Joint V E →ₗ[ℝ] Vec I where
  toFun z i := pair g (x i) z
  map_add' a b := by funext i; rw [map_add]; rfl
  map_smul' c a := by funext i; simp

def gram := (analyze g x).comp (synth x)

variable (a b : Vec I) (z : Joint V E)

omit [Fintype V] [Fintype E] in
theorem synthesis : synth x a = ∑ i, a i • x i := rfl

omit [Fintype I] in
theorem analysis_at (i : I) : analyze g x z i=pair g (x i) z := rfl

theorem transpose : dot I a (analyze g x z) = pair g (synth x a) z := by
  rw [dot_sum,synthesis,map_sum,LinearMap.sum_apply]
  exact sum_congr rfl (fun i _ => by rw [analysis_at,map_smul,LinearMap.smul_apply,smul_eq_mul])

theorem gram_identity : dot I a (gram g x b) = pair g (synth x a) (synth x b) :=
  transpose g x a _

theorem symmetric : dot I a (gram g x b) = dot I b (gram g x a) := by
  rw [gram_identity,gram_identity,pair_comm]

theorem gram_strict (ha : a ∈ LinearMap.range (analyze g x)) (hn : a ≠ 0) :
    0 < dot I a (gram g x a) := by
  obtain ⟨z,hz⟩ := ha
  rw [gram_identity]
  refine (positive g _).lt_of_ne fun he => ?_
  have hh := pairing_zero g _ z he.symm
  rw [←transpose,hz] at hh
  exact (dot_pos a hn).ne' hh

theorem gram_domain (a : Vec I) : gram g x a ∈ LinearMap.range (analyze g x) :=
  ⟨synth x a,rfl⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.synthesis
#print axioms Kasumi.PressureWork.analysis_at
#print axioms Kasumi.PressureWork.transpose
#print axioms Kasumi.PressureWork.gram_identity
#print axioms Kasumi.PressureWork.symmetric
#print axioms Kasumi.PressureWork.gram_strict
#print axioms Kasumi.PressureWork.gram_domain
