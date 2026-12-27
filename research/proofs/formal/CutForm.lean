import HermitePencil

namespace Kasumi.Cut
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

abbrev Vec (F : Type*) (n : ℕ) := Fin n → F
abbrev Mat (F : Type*) (n : ℕ) := Fin n → Fin n → F

def q (M : Mat F n) (w : Vec F n) := ∑ i, ∑ j, w i * w j * M i j
def pair (x y : Vec F n) := ∑ i, x i*y i
def join (x : F) (v : Vec F n) : Vec F (n+1) := Fin.cons x v
def entry (M : Mat F (n+1)) := M 0 0
def row (M : Mat F (n+1)) (i : Fin n) := (M 0 i.succ+M i.succ 0)/2
def tail (M : Mat F (n+1)) (i j : Fin n) := M i.succ j.succ
def schur (M : Mat F (n+1)) (i j : Fin n) :=
  tail M i j - row M i*row M j/entry M

variable (M : Mat F (n+1)) (x : F) (v : Vec F n)

theorem expand :
    q M (join x v) = entry M*x^2+2*x*pair (row M) v+q (tail M) v := by
  rw [q,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,join,Fin.cons_zero,Fin.cons_succ,entry,tail,q,sum_add_distrib]
  rw [show x*x*M 0 0 = M 0 0*x^2 by ring]
  unfold pair row
  rw [mul_sum,add_assoc (M 0 0*x^2) _ _,←add_assoc _ _ (∑ i, ∑ j, v i*v j*M i.succ j.succ)]
  rw [←sum_add_distrib]
  have he : (∑ i, (x*v i*M 0 i.succ+v i*x*M i.succ 0)) =
    ∑ i, 2*x*((M 0 i.succ+M i.succ 0)/2*v i) := by
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he]; ring

theorem eliminate :
    q (schur M) v = q (tail M) v - (pair (row M) v)^2/entry M := by
  unfold q schur pair
  simp only [mul_sub,sum_sub_distrib,pow_two,sum_mul_sum,sum_div]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem join_all (w : Vec F (n+1)) : join (w 0) (Fin.tail w) = w :=
  Fin.cons_self_tail w

theorem complete (ha : entry M ≠ 0) :
    q M (join x v) = entry M*(x+pair (row M) v/entry M)^2+q (schur M) v := by
  rw [expand,eliminate]
  field_simp
  ring

theorem pair_self (w : Vec F n) (h : pair w w=0) : ∀ i, w i=0 := by
  have he := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun i => w i*w i)
    (fun _ _ => mul_self_nonneg _)).mp h
  intro i
  exact mul_self_eq_zero.mp (he i (mem_univ _))

theorem zero_row (ha : entry M = 0) (hb : pair (row M) (row M) = 0) :
    q M (join x v) = q (tail M) v := by
  rw [expand,ha,pair]
  simp [pair_self _ hb]

end Kasumi.Cut
#print axioms Kasumi.Cut.expand
#print axioms Kasumi.Cut.eliminate
#print axioms Kasumi.Cut.join_all
#print axioms Kasumi.Cut.complete
#print axioms Kasumi.Cut.pair_self
#print axioms Kasumi.Cut.zero_row
