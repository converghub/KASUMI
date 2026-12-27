import PencilLeading

/-! Pair two ambiguous experiments crosswise. The difference of the two degree 2N polynomials drops to a scalar multiple of a degree at most N−1 difference. -/
noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

def joinRows (S T : Train a) : Train a := ⟨S.points++T.points, by
  intro p hp
  exact (List.mem_append.mp hp).elim (S.valid _) (T.valid _)⟩

def offset (S T : Train a) := product T-product S

theorem cross_sum (S T : Train a) (j : ℕ) :
    powers (joinRows S T).points j=powers S.points j+powers T.points j := by
  simp only [powers,testSum,joinRows,List.map_append,List.sum_append]

theorem joined (S T : Train a) :
    prodP (joinRows S T).points=prodP S.points*prodP T.points := by
  have h (xs : List ℝ) : prodP (xs++T.points)=prodP xs*prodP T.points := by
    induction xs with
    | nil => simp [prodP]
    | cons z xs ih => simp only [List.cons_append,prodP,ih,mul_assoc]
  exact h _

theorem difference (hp : Pair N S T) :
    prodP T.points=prodP S.points+C (offset S T) := by
  obtain ⟨z,h⟩ := constant_difference hp.left hp.right hp.matches'
  have he := congrArg (fun P : ℝ[X] => P.coeff (N-N)) h
  change (prodP S.points-prodP T.points).coeff _=(C z).coeff _ at he
  rw [coeff_sub,coeff S hp.left le_rfl,coeff T hp.right le_rfl,
    Nat.sub_self,coeff_C_zero] at he
  rw [offset,product,product,hp.left,hp.right,←neg_sub,he,map_neg]
  linear_combination -h

theorem offset_gap (hn : 0<N) (hp : Pair N S T) :
    (N:ℝ)*offset S T=orientation S T N := product_gap hn hp.left hp.right hp.matches'

theorem identity (hp : Pair N S T) (hq : Pair N A B) (he : offset S T=offset A B) :
    prodP (joinRows S B).points-prodP (joinRows T A).points=
    C (offset S T)*(prodP S.points-prodP A.points) := by
  rw [joined,joined,difference hp,difference hq,←he]
  ring

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.cross_sum
#print axioms Kasumi.Buried.Moment.Pencil.joined
#print axioms Kasumi.Buried.Moment.Pencil.difference
#print axioms Kasumi.Buried.Moment.Pencil.offset_gap
#print axioms Kasumi.Buried.Moment.Pencil.identity
