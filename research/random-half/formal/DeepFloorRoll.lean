import DeepFloorPaid

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Multi
variable {v z b : ℝ} {n q t : ℕ}


def total (n q k : ℕ) (s : Book) (t : ℕ → ℕ) :=
  ∑ j ∈ range (k+1), k.choose j *
    surplus (n-k) (q-j) (t j) (count (t j) (sample (n-k) (q-j) s))

theorem total_zero (n q : ℕ) (s : Book) (t : ℕ → ℕ) :
    total n q 0 s t = surplus n q (t 0) (count (t 0) (sample n q s)) := by
  simp [total]

theorem total_step (n q k : ℕ) (s : Book) (t : ℕ → ℕ) :
    total (n+1) (q+1) (k+1) s t =
      total n (q+1) k s t + total n q k s (fun i => t (i+1)) := by
  simp only [total,Nat.add_sub_add_right]
  rw [pascal]
  simp only [Nat.add_sub_add_right]

theorem stretch_surplus (a n q t : ℕ) (r : Totals) :
    surplus n q t (stretch a r) = a*surplus n q t r := by
  unfold surplus stretch
  split_ifs
  · have hh : max (a*r.lo) (a*r.hi) = a*max r.lo r.hi := by
      rcases le_total r.lo r.hi with h|h
      · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left _ h)]
      rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left _ h)]
    rw [hh,mul_left_comm 2 a,Nat.mul_sub]
  · exact (Nat.mul_zero _).symm

theorem total_eq (n q k : ℕ) (s : Book) (t : ℕ → ℕ) :
    total n q k s t =
      ∑ j ∈ range (k+1), surplus (n-k) (q-j) (t j)
        (count (t j) (Multi.weights n q k j s)) := by
  simp only [total,Multi.weights,count_times,stretch_surplus]

def roll (n q k : ℕ) (t : ℕ → ℕ) : ℕ → ℕ → Book → ℕ
  | _, 0, _ => 0
  | j, d+1, s => surplus (n-k) (q-j) (t j) (count (t j) s) +
    roll n q k t (j+1) d (advance n q k j s)

theorem block {n q k j d : ℕ} (s : Book) (t : ℕ → ℕ) (hq : k ≤ q)
    (hs : ∀ b ∈ s, q+b.x+k ≤ n) (hj : j+d ≤ k) :
    roll n q k t j d (Multi.weights n q k j s) =
      ∑ i ∈ range d, surplus (n-k) (q-(j+i)) (t (j+i))
        (count (t (j+i)) (Multi.weights n q k (j+i) s)) := by
  induction d generalizing j with
  | zero => simp [roll]
  | succ d ih =>
    rw [roll,update s hq hs (by omega),ih (by omega),sum_range_succ']
    simp only [Nat.add_zero,show ∀ i, j+1+i = j+(i+1) from fun i => by omega,add_comm]

def bill (n q k j d : ℕ) (s : Book) (t : ℕ → ℕ) :=
  roll n q k t j d (Multi.init n q k j s)

theorem bill_le {n q k j d : ℕ} (s : Book) (t : ℕ → ℕ) (hq : k ≤ q)
    (hs : ∀ b ∈ s, q+b.x+k ≤ n) (hj : j+d ≤ k) :
    bill n q k j d s t ≤ total n q k s t := by
  rw [bill,init_eq,block s t hq hs hj,total_eq]
  apply le_trans _ (sum_le_sum_of_subset (range_mono (by omega : j+d ≤ k+1)))
  rw [sum_range_add]
  exact Nat.le_add_left _ _

end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.total_step
#print axioms Kasumi.Grid.Deep.Spread.bill_le
