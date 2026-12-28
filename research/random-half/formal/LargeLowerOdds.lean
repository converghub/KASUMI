import LargeLowerSlice

/-! Integer weights of the two testing experiments. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

namespace Odds
variable {p q t k j : ℕ}

def atom (p q k j : ℕ) := k.choose j * (p+q-k).choose (p-j)

theorem total (hp : k ≤ p) (q : ℕ) :
    (∑ j ∈ range (k+1), atom p q k j) = (p+q).choose p := by
  have hx : (∑ j ∈ range (p+1), atom p q k j) = (p+q).choose p := by
    have ht := Band.ways_total (show k ≤ p+q by omega) p
    unfold Band.ways at ht
    unfold atom
    exact_mod_cast ht
  rw [← hx]
  exact sum_subset (range_mono (by omega : k+1 ≤ p+1)) fun j _ hj => by
    simp only [atom,Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega : k < j),
      zero_mul]

theorem reflect (hp : k ≤ p) (hq : k ≤ q) (hj : j ≤ k) :
    atom p q k (k-j) = atom q p k j := by
  unfold atom
  rw [Nat.choose_symm hj,Nat.add_comm q p,show p-(k-j) = p+q-k-(q-j) by omega,
    Nat.choose_symm (by omega)]

theorem next_step (hp : k ≤ p) (hq : k ≤ q) (hj : j < k) :
    atom p q k (j+1) * ((j+1)*(q-k+(j+1))) = atom p q k j * ((k-j)*(p-j)) := by
  have ht := Nat.choose_succ_right_eq (p+q-k) (p-(j+1))
  rw [show p-(j+1)+1 = p-j by omega,show p+q-k-(p-(j+1)) = q-k+(j+1) by omega] at ht
  calc
    _ = (k.choose (j+1)*(j+1)) * ((p+q-k).choose (p-(j+1))*(q-k+(j+1))) := by
        unfold atom; ring
    _ = _ := by rw [← ht,Nat.choose_succ_right_eq]; unfold atom; ring

theorem block_sum (t : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (2*t+1), f j =
      f t + ∑ i ∈ range t, (f (t+i+1) + f (2*t-(t+i+1))) := by
  rw [show 2*t+1 = t+(t+1) by omega,sum_range_add,sum_range_succ' (fun x => f (t+x)),
    ← sum_range_reflect f t,sum_add_distrib]
  have hx (i : ℕ) : 2*t-(t+i+1) = t-1-i := by omega
  simp_rw [hx,← Nat.add_assoc,Nat.add_zero]
  omega

def a (p q t i : ℕ) := atom p q (2*t) (t+i)
abbrev Rule := ℕ → ℕ → ℕ → ℕ
def count : Rule := fun x y z => x+y+z

def track (J : Rule) (p q r t u v i : ℕ) :=
  J (u*a p q t 0) (u*a q p t 0) (v*a r r t 0) +
    ∑ j ∈ range i, 2 * J (u*a p q t (j+1)) (u*a q p t (j+1)) (v*a r r t (j+1))

theorem first (hp : 2*t ≤ p) (hq : 2*t ≤ q) : a p q t 0 = a q p t 0 := by
  simpa only [a,Nat.add_zero,show 2*t-t=t by omega] using reflect hp hq (by omega : t ≤ 2*t)

theorem corner_scale (x y z u : ℕ) : corner (x*u) (y*u) (z*u) = corner x y z*u := by
  unfold corner
  simp only [min_mul_of_nonneg _ _ (Nat.zero_le u),add_mul,mul_assoc]

theorem track_end {r : ℕ} (hp : 2*t ≤ p) (hq : 2*t ≤ q) (hr : 2*t ≤ r) (u v : ℕ)
    (J : Rule) (hs : ∀ x y z, J y x z = J x y z) :
    track J p q r t u v t = ∑ j ∈ range (2*t+1),
      J (u*atom p q (2*t) j) (u*atom q p (2*t) j) (v*atom r r (2*t) j) := by
  rw [block_sum]
  unfold track
  congr 1
  apply sum_congr rfl
  intro i hi
  have hl : t+i+1 ≤ 2*t := by simp only [mem_range] at hi; omega
  rw [reflect hp hq hl,reflect hq hp hl,reflect hr hr hl,hs (u*atom p q _ _)]
  simp only [a,← Nat.add_assoc,two_mul]

theorem corner_end {r : ℕ} (hp : 2*t ≤ p) (hq : 2*t ≤ q) (hr : 2*t ≤ r)
    (hn : p+q = r+r) (u v : ℕ) :
    track corner p q r t u v t = overlap (p+q) p q r (2*t) u v := by
  rw [track_end hp hq hr _ _ _ (by intro x y z; unfold corner; rw [add_comm y x,min_comm
    (2*y+z)])]
  apply sum_congr rfl
  intro i _
  unfold atom
  rw [Nat.add_comm q p,← hn,mul_comm ((2*t).choose i) _,mul_comm ((2*t).choose i) _,
    mul_comm ((2*t).choose i) _,← mul_assoc,← mul_assoc,← mul_assoc,corner_scale]
  exact mul_comm _ _

theorem count_end {r : ℕ} (hp : 2*t ≤ p) (hq : 2*t ≤ q) (hr : 2*t ≤ r)
    (hn : p+q = r+r) (u v : ℕ) :
    track count p q r t u v t = volume (p+q) p q r u v := by
  rw [track_end hp hq hr _ _ _ (by intro x y z; unfold count; rw [add_comm y x])]
  simp only [count,sum_add_distrib,← mul_sum,total hp,total hq,total hr,volume,
    Nat.add_comm q p,← hn]

end Odds

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Odds.corner_end
#print axioms Kasumi.Grid.Large.Odds.count_end
