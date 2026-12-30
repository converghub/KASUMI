import ImpactConeStrict

/-! Two-sided observations with interval multiplicative coefficients and absolute measurement radii. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]

variable [Fintype J] {lo hi A : J → I → K} {y r : I → K} {x d : J → K}


def stack (lo hi : J → I → K) (j : J) (k : I × Bool) :=
  if k.2 then lo j k.1 else -hi j k.1

def rhs (y r : I → K) (k : I × Bool) :=
  if k.2 then y k.1+r k.1 else r k.1-y k.1

def Within (lo hi : J → I → K) (y r : I → K) (x : J → K) :=
  ∀ i, act univ lo x i ≤ y i+r i ∧ y i-r i ≤ act univ hi x i

def Observes (A : J → I → K) (y r : I → K) (x : J → K) :=
  ∀ i, |act univ A x i-y i| ≤ r i

def Between (lo hi A : J → I → K) := ∀ j i, lo j i ≤ A j i ∧ A j i ≤ hi j i

def Outer (lo hi : J → I → K) (y r : I → K) (d : J → K) :=
  Fits (stack lo hi) (rhs y r) d

omit [Fintype I] in
theorem rows_iff :
    (∀ k, act univ (stack lo hi) x k ≤ rhs y r k) ↔ Within lo hi y r x := by
  have he (i : I) :
      act univ (stack lo hi) x (i,false) = -act univ hi x i := by
    simp only [act,stack,Bool.false_eq_true,↓reduceIte,mul_neg,sum_neg_distrib]
  constructor
  · intro h i
    refine ⟨h (i,true),?_⟩
    have hh := h (i,false)
    rw [he] at hh
    change -act univ hi x i ≤ r i-y i at hh
    linarith only [hh]
  rintro h ⟨i,t⟩
  cases t with
  | true => exact (h i).1
  | false =>
    rw [he]
    change -act univ hi x i ≤ r i-y i
    linarith only [(h i).2]

omit [Fintype I] in
theorem outer_iff :
    Outer lo hi y r d ↔ ∃ x, Pattern d x ∧ Within lo hi y r x :=
  exists_congr fun _ => and_congr_right fun _ => rows_iff

omit [Fintype I] in
theorem diagonal :
    Within A A y r x ↔ Observes A y r x := by
  unfold Within Observes
  refine forall_congr' fun i => ?_
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

omit [Fintype I] in
theorem act_mono (hn : ∀ j, 0 ≤ x j) (hle : ∀ j i, lo j i ≤ hi j i) (i : I) :
    act univ lo x i ≤ act univ hi x i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j i) (hn j)

omit [Fintype I] in
theorem sandwich (hm : Between lo hi A) (hx : Pattern d x) :
    (Within hi lo y r x → Observes A y r x) ∧
    (Observes A y r x → Within lo hi y r x) := by
  have ha := act_mono (fun j => (hx j).1) (fun j i => (hm j i).1)
  have hb := act_mono (fun j => (hx j).1) (fun j i => (hm j i).2)
  rw [←diagonal]
  exact ⟨fun h i => ⟨(hb i).trans (h i).1,(h i).2.trans (ha i)⟩,
    fun h i => ⟨(ha i).trans (h i).1,(h i).2.trans (hb i)⟩⟩

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.rows_iff
#print axioms Kasumi.Impact.Cone.outer_iff
#print axioms Kasumi.Impact.Cone.diagonal
#print axioms Kasumi.Impact.Cone.act_mono
#print axioms Kasumi.Impact.Cone.sandwich
