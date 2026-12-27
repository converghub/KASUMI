import InteriorRankSorting

/-! Sorting cannot magnify a common bound on the coordinate errors. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

def below (f : Fin n → ℝ) (a : ℝ) := Finset.univ.filter (fun i => f i≤a)

theorem rank_count (hf : Monotone f) (i : Fin n) (a : ℝ) :
    i.val<(below f a).card ↔ f i≤a := by
  constructor
  · intro h
    by_contra! hx
    have hs : below f a⊆Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge fun hg =>
        not_le.mpr (hx.trans_le (hf hg)) (Finset.mem_filter.mp hj).2
    exact (Nat.not_lt_of_le ((Finset.card_mono hs).trans_eq (Fin.card_Iio _))) h
  intro h
  have hs : Finset.Iic i⊆below f a := fun j hj =>
    Finset.mem_filter.mpr ⟨mem_univ _,(hf (Finset.mem_Iic.mp hj)).trans h⟩
  exact (Fin.card_Iic _).symm.trans_le (Finset.card_mono hs)

theorem below_size (f : Fin n → ℝ) (a : ℝ) :
    (below f a).card=∑ i, if f i≤a then 1 else 0 := by
  simp only [←Finset.sum_filter,below,Finset.sum_const,smul_eq_mul,mul_one]

theorem below_invariant (f : Fin n → ℝ) (a : ℝ) :
    (below (ordered f) a).card=(below f a).card := by
  have he := ((ordered_list f).map (fun x => if x≤a then 1 else 0)).sum_eq
  rw [below_size,below_size]
  rwa [List.map_ofFn,List.map_ofFn,List.sum_ofFn,List.sum_ofFn] at he

theorem upper_rank (h : ∀ i, f i≤g i+d) (i : Fin n) :
    ordered f i≤ordered g i+d := by
  have hs : below g (ordered g i)⊆below f (ordered g i+d) := fun j hj =>
    Finset.mem_filter.mpr ⟨mem_univ _,(h j).trans (add_le_add
      (Finset.mem_filter.mp hj).2 le_rfl)⟩
  rw [←rank_count (ordered_mono f),below_invariant]
  have hh := (rank_count (ordered_mono g) i (ordered g i)).mpr le_rfl
  rw [below_invariant] at hh
  exact hh.trans_le (Finset.card_mono hs)

theorem ordered_error (h : ∀ i, |f i-g i|≤d) (i : Fin n) :
    |ordered f i-ordered g i|≤d := by
  have hl := upper_rank (f:=f) (g:=g) (d:=d)
    (fun j => by linarith only [(abs_le.mp (h j)).2]) i
  have hr := upper_rank (f:=g) (g:=f) (d:=d)
    (fun j => by linarith only [(abs_le.mp (h j)).1]) i
  rw [abs_le]
  constructor <;> linarith only [hl,hr]

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.rank_count
#print axioms Kasumi.InteriorRank.below_size
#print axioms Kasumi.InteriorRank.below_invariant
#print axioms Kasumi.InteriorRank.upper_rank
#print axioms Kasumi.InteriorRank.ordered_error
