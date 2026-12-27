import PencilTransfer

/-! Turn any number of equality constraints on measured moments into one contiguous block of signed powers. -/
noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

structure Layer (N K : ℕ) (S T A B : Train a) : Prop where
  pair : Pair N A B
  same : offset S T=offset A B
  fixed : Matches K S A

def Wins (N K : ℕ) (D : Jet) (S T : Train a) :=
  ∀ A B : Train a, Layer N K S T A B → diff D A B ≤ diff D S T

def layer (K : ℕ) (S T : Train a) (N : ℕ) :=
  feasible a (signs (N:=N)) (N-1) ∩
    {r | ∀ j : Fin (N+K), constraint signs j r=lastGap (j.val+1) S T}

theorem zero_match (hs : S.points.length=N) (ht : T.points.length=N) :
    powers S.points 0=powers T.points 0 := by rw [zero_power,zero_power,hs,ht]

theorem layer_iff (hn : 0<N) (hp : Pair N S T) (hd : offset S T≠0) (hk : K≤N)
    {r : Coords N} (us : row r true=A.points) (ut : row r false=B.points) :
    r ∈ layer K S T N ↔ Layer N K S T A B := by
  have ha : A.points.length=N := by rw [←us,count_row]
  have hb : B.points.length=N := by rw [←ut,count_row]
  constructor
  · rintro ⟨hr,hc⟩
    have hq : Pair N A B := ⟨ha,hb,(feasible_iff r A B us ut).mp hr⟩
    have hg : agree (N+K) S T A B := by
      intro j hj
      cases j with
      | zero => rw [lastGap,lastGap,zero_match hp.left hp.right,zero_match ha hb,
          sub_self,sub_self]
      | succ i =>
        have he := hc ⟨i,hj⟩
        rw [constraint,signed_sum,us,ut] at he
        exact he.symm
    have he : offset S T=offset A B := by
      apply mul_left_cancel₀ (by positivity : (N:ℝ)≠0)
      rw [offset_gap hn hp,offset_gap hn hq,orientation,orientation,hg _ (by omega)]
    exact ⟨hq,he,(coordinates hp hq he hd hk).mp hg⟩
  rintro ⟨hq,he,hm⟩
  refine ⟨(feasible_iff r A B us ut).mpr hq.matches',?_⟩
  intro j
  rw [constraint,signed_sum,us,ut]
  exact ((coordinates hp hq he hd hk).mpr hm _ j.isLt).symm

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.zero_match
#print axioms Kasumi.Buried.Moment.Pencil.layer_iff
