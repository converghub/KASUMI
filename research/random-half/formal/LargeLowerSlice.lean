import HyperMath

/-! Finite populations with fixed totals. Repeated reads and arbitrary
adaptive rules need no independence assumption. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

variable {I : Type} [DecidableEq I]

def mass (U : Finset I) (p : ℕ) (f : Finset I → ℝ) : ℝ :=
  ∑ A ∈ powersetCard p U, f A

theorem sum_card_insert {α : Type} [AddCommMonoid α] (U : Finset I) {i : I} (hi : i ∉ U)
    (p : ℕ) (f : Finset I → α) :
    (∑ A ∈ powersetCard (p+1) (insert i U), f A) =
      (∑ A ∈ powersetCard (p+1) U, f A) + ∑ A ∈ powersetCard p U, f (insert i A) := by
  have he : ∀ A ∈ U.powerset, i ∉ A :=
    fun _ hA h => hi ((mem_powerset.mp hA) h)
  have hd : Disjoint U.powerset (image (insert i) U.powerset) := by
    apply disjoint_left.mpr
    intro A hA hh
    obtain ⟨B,_,rfl⟩ := mem_image.mp hh
    exact he _ hA (mem_insert_self ..)
  have hj : Set.InjOn (insert i) (↑U.powerset : Set (Finset I)) := by
    intro A hA B hB h
    have ht := congrArg (fun T : Finset I => erase T i) h
    simpa only [erase_insert (he A hA),erase_insert (he B hB)] using ht
  simp only [powersetCard_eq_filter,powerset_insert,sum_filter,sum_union hd,sum_image hj]
  congr 1
  apply sum_congr rfl
  intro A hA
  simp only [card_insert_of_not_mem (he A hA),Nat.add_right_cancel_iff]

theorem mass_insert (U : Finset I) {i : I} (hi : i ∉ U) (p : ℕ) (f : Finset I → ℝ) :
    mass (insert i U) (p+1) f = mass U (p+1) f + mass U p (fun A => f (insert i A)) :=
  sum_card_insert U hi p f

def corner (x y z : ℕ) : ℕ := min (x+y) (min (2*x+z) (2*y+z))

def overlap (n p q r k u v : ℕ) : ℕ :=
  ∑ j ∈ range (k+1), k.choose j * corner (u*(n-k).choose (p-j))
    (u*(n-k).choose (q-j)) (v*(n-k).choose (r-j))

def volume (n p q r u v : ℕ) := u*n.choose p + u*n.choose q + v*n.choose r

theorem overlap_zero (n p q r u v : ℕ) :
    overlap n p q r 0 u v = corner (u*n.choose p) (u*n.choose q) (v*n.choose r) := by
  simp [overlap]

theorem pascal (k : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range (k+2), (k+1).choose j * f j) =
    (∑ j ∈ range (k+1), k.choose j * f j) +
    (∑ j ∈ range (k+1), k.choose j * f (j+1)) := by
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,add_mul,sum_add_distrib,Nat.choose_zero_right,one_mul]
  rw [add_comm _ (∑ x ∈ range (k+1), k.choose (x+1) * f (x+1)),add_right_comm]
  have hz : k.choose (k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  conv_lhs => lhs; lhs; rw [sum_range_succ]
  rw [hz,zero_mul,add_zero]
  conv_rhs => lhs; rw [sum_range_succ',Nat.choose_zero_right,one_mul]

theorem overlap_step (n p q r k u v : ℕ) : overlap (n+1) (p+1) (q+1) (r+1) (k+1) u v =
    overlap n (p+1) (q+1) (r+1) k u v + overlap n p q r k u v := by
  simp only [overlap,Nat.add_sub_add_right]
  rw [pascal]
  simp only [Nat.add_sub_add_right]

theorem corner_bound (x y z : ℕ) {C t : ℝ} (hC : 0 ≤ C) :
    (corner x y z : ℝ) * C ≤ x * |C-t| + y * |-C-t| + z * |0-t| := by
  let b : ℝ := corner x y z
  have hx : b ≤ x+y := by unfold b corner; exact_mod_cast min_le_left (x+y) (min (2*x+z) (2*y+z))
  have hy : b ≤ 2*x+z := by unfold b corner; exact_mod_cast
    (min_le_right (x+y) _).trans (min_le_left (2*x+z) (2*y+z))
  have hz : b ≤ 2*y+z := by unfold b corner; exact_mod_cast
    (min_le_right (x+y) _).trans (min_le_right (2*x+z) (2*y+z))
  let s := max (-C) (min C t)
  have hs : -C ≤ s := le_max_left _ _
  have h' : s ≤ C := max_le (by linarith only [hC]) (min_le_left _ _)
  have hclip (a : ℝ) (ha : |a| ≤ C) : |a-s| ≤ |a-t| := clip_loss ha t
  have h1 := mul_le_mul_of_nonneg_left (hclip C (abs_of_nonneg hC).le)
    (Nat.cast_nonneg (α:=ℝ) x)
  have h2 := mul_le_mul_of_nonneg_left (hclip (-C) (by rw [abs_neg,abs_of_nonneg hC]))
    (Nat.cast_nonneg (α:=ℝ) y)
  have h3 := mul_le_mul_of_nonneg_left (hclip 0 (by rwa [abs_zero])) (Nat.cast_nonneg (α:=ℝ) z)
  refine le_trans ?_ (add_le_add (add_le_add h1 h2) h3)
  rw [abs_of_nonneg (sub_nonneg.mpr h'),abs_of_nonpos (sub_nonpos.mpr hs),zero_sub,abs_neg]
  change b*C ≤ _
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h'),
      mul_le_mul_of_nonneg_right hz h]
  rw [abs_of_nonpos h]
  linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ C+s by linarith only [hs]),
    mul_le_mul_of_nonneg_right hy (neg_nonneg.mpr h)]

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.mass_insert
#print axioms Kasumi.Grid.Large.overlap_step
#print axioms Kasumi.Grid.Large.corner_bound
