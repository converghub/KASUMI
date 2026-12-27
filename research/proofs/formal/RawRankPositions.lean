import RawRankQuantile

/-! A sorted candidate satisfies the pointwise observations if and only if it passes both rank cuts at every position. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}

def Inside (z : ℝ) (b : Span) := z∈Fiber.interval b
def Places (U : List ℝ) (B : List Span) := U.Forall₂ Inside B
def Compatible (U : List ℝ) (B : List Span) := ∃ V, V.Perm U ∧ Places V B
def lows (B : List Span) := B.map fun b => (b.1:ℝ)
def highs (B : List Span) := B.map fun b => (b.2:ℝ)
def Chain (B : List Span) := (lows B).Pairwise (·≤·) ∧ (highs B).Pairwise (·≤·)
def lower (B : List Span) (i : Fin B.length) : Cut := ⟨B[i].1,false,i.val⟩
def upper (B : List Span) (i : Fin B.length) : Cut := ⟨B[i].2,true,B.length-(i.val+1)⟩
def cuts (B : List Span) := List.ofFn (lower B) ++ List.ofFn (upper B)

variable {B : List Span}

theorem accept_perm (hp : U.Perm V) (c : Cut) : Accept U c ↔ Accept V c := by
  unfold Accept
  rw [count_perm (hp.map _)]

theorem all_cuts (U : List ℝ) (B : List Span) :
    (∀ c∈cuts B, Accept U c) ↔ ∀ i, Accept U (lower B i) ∧ Accept U (upper B i) := by
  rw [cuts,List.forall_mem_append,forall_and]
  simp [List.mem_ofFn]

theorem positions (hs : U.Pairwise (·≤·)) (he : U.length=B.length) :
    (∀ c∈cuts B, Accept U c) ↔ Places U B := by
  rw [all_cuts,Places,List.forall₂_iff_get,and_iff_right he]
  have hu (i : Fin B.length) : i.val<U.length := by rw [he];exact i.isLt
  have hm (i : Fin B.length) :
      Accept U (lower B i) ∧ Accept U (upper B i) ↔ Inside (U.get ⟨i.val, hu i⟩) (B.get i) := by
    unfold lower upper
    have hh := upper_rank hs (hu i) B[i].2
    rw [show B.length-(i.val+1)=U.length-(i.val+1) by omega,lower_rank hs (hu i),hh]
    rfl
  constructor
  · intro h i h₁ h₂
    exact (hm ⟨i,h₂⟩).mp (h _)
  intro h i
  exact (hm i).mpr (h _ (hu i) i.isLt)

end Kasumi.RawRank
#print axioms Kasumi.RawRank.accept_perm
#print axioms Kasumi.RawRank.all_cuts
#print axioms Kasumi.RawRank.positions
