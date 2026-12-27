import PressureWorkGram
import PressureWorkCG

/-! Exact CG in the certificate coefficients terminates at their cyclic grade, including singular Gram matrices. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {I : Type*} [Fintype I] (x : I → Joint V E)

open ExactCG FullKrylov

variable (z : Joint V E)

def fitSteps := grade (gram g x) (analyze g x z)
def fitRun (n : ℕ) := solve (dot I) (gram g x) (analyze g x z) 0 n
def fit := fitRun g x z (Fintype.card I)

theorem fit_size : fitSteps g x z ≤ Fintype.card I := by
  have hs : ∀ v ∈ LinearMap.range (analyze g x), gram g x v ∈ LinearMap.range (analyze g x) :=
    fun v _ => gram_domain g x v
  refine (grade_le _ _ _ hs (LinearMap.mem_range_self _ z)).trans ?_
  simpa only [finrank_pi] using (LinearMap.range (analyze g x)).finrank_le

theorem fit_exact (n : ℕ) :
    gram g x (fitRun g x z n)=analyze g x z ↔ fitSteps g x z ≤ n := by
  constructor
  · intro he
    simpa only [map_zero,sub_zero,fitSteps] using cg_needs _ _ _ n he
  intro hn
  let b := analyze g x z
  let T := gram g x
  let K := cyclic T b
  have st : ∀ a ∈ K, T a ∈ K := (closed T b).2
  have mem : b - T 0 ∈ K := by
    rw [map_zero,sub_zero]
    exact (closed T b).1
  have dom : K ≤ LinearMap.range (analyze g x) :=
    contained _ _ _ (fun a _ => gram_domain g x a) (LinearMap.mem_range_self _ z) _
  have ht (u v : K) :
      induced K u (T.restrict st v) = induced K v (T.restrict st u) :=
    symmetric g x _ _
  have hp (u : K) (hu : u ≠ 0) :
      0 < induced K u (T.restrict st u) :=
    gram_strict g x u (dom u.property) (fun h => hu (Subtype.ext h))
  have hh := ExactCG.exact (induced K) (T.restrict st) (⟨b-T 0,mem⟩ : K) 0 ⊤ (induced_symm K)
    (induced_pos K) ht hp (fun _ _ => Submodule.mem_top)
    Submodule.mem_top n (by rw [finrank_top]; exact hn)
  change T (solve (dot I) T b 0 n)=b
  rw [lift_solve _ _ st _ _ mem,map_add]
  exact (congrArg (T 0 + ·) (congrArg Subtype.val hh)).trans (add_sub_cancel _ _)

theorem fitted : gram g x (fit g x z)=analyze g x z :=
  (fit_exact ..).mpr (fit_size ..)

theorem fit_orth (a : Vec I) :
    pair g (synth x a) (z-synth x (fit g x z))=0 := by
  rw [←transpose,map_sub,show analyze g x (synth x (fit g x z))=analyze g x z from fitted g x z,sub_self,map_zero]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.fit_size
#print axioms Kasumi.PressureWork.fit_exact
#print axioms Kasumi.PressureWork.fitted
#print axioms Kasumi.PressureWork.fit_orth
