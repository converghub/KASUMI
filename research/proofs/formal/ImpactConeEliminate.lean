import ImpactConeRestore

/-! Projection of the dual test and extension of the primal witness for one eliminated nonnegative coordinate. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]


def Dual (s : Finset J) (A : J → I → K) (b : I → K) :=
  ∀ v : I → K, (∀ i, 0 ≤ v i) → (∀ j ∈ s, 0 ≤ pair v (A j)) → 0 ≤ pair v b

def Primal (s : Finset J) (A : J → I → K) (b : I → K) :=
  ∃ x : J → K, (∀ j, 0 ≤ x j) ∧ ∀ i, act s A x i ≤ b i

variable [DecidableEq J] [DecidableEq I] {A : J → I → K} {b : I → K} {s : Finset J} {j : J}

theorem reduce (h : Dual (insert j s) A b) :
    Dual s (fun k ik => pair (cancel (A j) ik) (A k)) (fun ik => pair (cancel (A j) ik) b) := by
  let G := cancel (A j)
  intro v hv ha
  have hw : ∀ i, 0 ≤ combine G v i := fun i =>
    sum_nonneg fun ik _ => mul_nonneg (hv ik) (cancel_nonnegative _ ik i)
  have hx : ∀ k ∈ insert j s, 0 ≤ pair (combine G v) (A k) := by
    intro k hk
    rw [combine_pair]
    rcases mem_insert.mp hk with rfl|hl
    · exact sum_nonneg fun ik _ => mul_nonneg (hv ik) (cancel_bound _ ik)
    exact ha k hl
  have hz := h _ hw hx
  rw [combine_pair] at hz
  exact hz

theorem extend (hj : j ∉ s)
    (h : Primal s (fun k ik => pair (cancel (A j) ik) (A k))
      (fun ik => pair (cancel (A j) ik) b)) :
    Primal (insert j s) A b := by
  obtain ⟨x,hx,ha⟩ := h
  have hb (ik) : 0 ≤ pair (cancel (A j) ik) (fun i => b i-act s A x i) := by
    rw [pair_sub,flip]
    exact sub_nonneg.mpr (ha ik)
  obtain ⟨u,hu,hp⟩ := back hb
  let y := Function.update x j u
  refine ⟨y,fun i => ?_,fun i => ?_⟩
  · unfold y
    by_cases hi : i = j
    · rw [hi,Function.update_self]
      exact hu
    rw [Function.update_of_ne hi]
    exact hx i
  have he : act s A y i = act s A x i := by
    refine sum_congr rfl fun k hk => ?_
    exact congrArg (fun z => z*A k i) (Function.update_of_ne
      (show k ≠ j from fun h => hj (h ▸ hk)) _ _)
  rw [act,sum_insert hj,show y j = u from Function.update_self ..]
  change u*A j i+act s A y i ≤ _
  rw [he]
  exact (le_sub_iff_add_le.mp (hp i))

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.reduce
#print axioms Kasumi.Impact.Cone.extend
