import Sampling

/-! Hypergeometric loss certificates by exact summation by parts.
The coefficients stay real after the integer counts are cast. -/
noncomputable section
namespace Kasumi.Band
open Finset

def ways (N k p j : ℕ) := (↑(p.choose j * (N-p).choose (k-j)) : ℝ)

theorem ways_nonneg (N k p j : ℕ) : 0 ≤ ways N k p j := Nat.cast_nonneg _

theorem sum_ways {V : Type} [DecidableEq V] {A P : Finset V} (hP : P ⊆ A)
    (k : ℕ) (f : ℕ → ℝ) :
    (∑ S ∈ powersetCard k A, f (S ∩ P).card) =
      ∑ j ∈ range (k+1), ways A.card k P.card j * f j := by
  have hs : ∀ S ∈ powersetCard k A, (S ∩ P).card ∈ range (k+1) := by
    intro S hS
    have h := card_le_card (inter_subset_left : S ∩ P ⊆ S)
    rw [(mem_powersetCard.mp hS).2] at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  rw [← sum_fiberwise_of_maps_to (g := fun S => (S ∩ P).card) hs]
  refine sum_congr rfl fun j hj => ?_
  rw [ways,← fiber_size A P hP k j (Nat.le_of_lt_succ (mem_range.mp hj)),
    ← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hS => congrArg f (mem_filter.mp hS).2

theorem ways_total {N p : ℕ} (hp : p ≤ N) (k : ℕ) :
    (∑ j ∈ range (k+1), ways N k p j) = (N.choose k : ℝ) := by
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq
    (show p ≤ (univ : Finset (Fin N)).card by simpa using hp)
  have h := sum_ways hP k (fun _ => 1)
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_fin,hc] using h.symm

private theorem cast_shift (p j : ℕ) :
    (p.choose (j+1) : ℝ) * (j+1:ℝ) = (p.choose j : ℝ) * ((p:ℝ)-j) := by
  rcases le_or_gt j p with h|h
  · have ht := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq p j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at ht
    exact ht
  · rw [Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (show p < j+1 by omega)]
    simp

theorem ways_shift {N p k j : ℕ} (hp : p ≤ N) (hj : j < k) :
    ways N k p j * ((p:ℝ)-j) * ((k:ℝ)-j) =
      ways N k p (j+1) * (j+1:ℝ) * ((N:ℝ)-p-k+(j+1)) := by
  have h := cast_shift (N-p) (k-(j+1))
  rw [show k-(j+1)+1 = k-j by omega,Nat.cast_sub (show j+1 ≤ k by omega),
    Nat.cast_sub hp,Nat.cast_add,Nat.cast_one] at h
  rw [show (k:ℝ) - (j+1) + 1 = k-j by ring,show
    (N:ℝ)-p-(k-(j+1)) = N-p-k+(j+1) by ring] at h
  simp only [ways,Nat.cast_mul]
  calc
    _ = ((p.choose j:ℝ) * (p-j:ℝ)) * (((N-p).choose (k-j) : ℝ) * (k-j:ℝ)) := by ring
    _ = _ := by rw [h,← cast_shift]; ring

/-- The exchange identity for a uniform subset. -/
theorem balance {N p : ℕ} (hp : p ≤ N) (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (k+1), ways N k p j * ((p:ℝ)-j) * ((k:ℝ)-j) * f (j+1)) =
    ∑ j ∈ range (k+1), ways N k p j * j * ((N:ℝ)-p-k+j) * f j := by
  rw [sum_range_succ]
  conv_rhs => rw [sum_range_succ']
  simp only [sub_self,mul_zero,zero_mul,add_zero,Nat.cast_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [ways_shift hp (mem_range.mp hj),Nat.cast_add,Nat.cast_one]

/-- Variance of the sample-complement contrast. -/
theorem half_moment {p k : ℕ} (hp : p ≤ 2*k) :
    (2*(k:ℝ)-1) * (∑ j ∈ range (k+1), ways (2*k) k p j * (4*j - 2*(p:ℝ))^2) =
      ((2*k).choose k:ℝ) * ((2*(k:ℝ))^2 - (2*(p:ℝ)-2*k)^2) := by
  have h := balance hp k (fun j => 4*j - 2*(p:ℝ) - 2)
  rw [← ways_total hp, sum_mul, mul_sum]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (fun u : ℝ => 4*u) (sub_eq_zero.mpr h.symm)).trans (mul_zero 4))
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

end Kasumi.Band
#print axioms Kasumi.Band.balance
#print axioms Kasumi.Band.half_moment
