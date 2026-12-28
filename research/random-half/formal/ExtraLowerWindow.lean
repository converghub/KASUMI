import ExtraLowerSweep

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Multi
open Cert


/- A central block of the experiment suffices since the omitted costs
   are nonnegative. The witness gives one median candidate per count. -/
def chooseFast (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => chooseFast n j * (n-j) / (j+1)

theorem choose_eq (n j : ℕ) : chooseFast n j = n.choose j := by
  induction j with
  | zero => simp [chooseFast]
  | succ j ih =>
    rw [chooseFast,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by positivity)]

def seed (n q : ℕ) (s : Book) : Book :=
  s.map fun b => ⟨b.x,b.w*chooseFast n (q+b.x)⟩

theorem seed_eq (n q : ℕ) (s : Book) : seed n q s = sample n q s := by
  simp only [seed,sample,choose_eq]

def init (n q k j : ℕ) (s : Book) :=
  times (chooseFast k j) (seed (n-k) (q-j) s)

theorem init_eq (n q k j : ℕ) (s : Book) : init n q k j s = weights n q k j s := by
  rw [init,choose_eq,seed_eq,weights]

def roll (n q k : ℕ) (t : ℕ → ℕ) : ℕ → ℕ → Book → ℕ
  | _, 0, _ => 0
  | j, d+1, s => credit (count (t j) s) + roll n q k t (j+1) d (advance n q k j s)

theorem block {n q k j d : ℕ} (s : Book) (t : ℕ → ℕ) (hq : k ≤ q)
    (hs : ∀ b ∈ s, q+b.x+k ≤ n) (hj : j+d ≤ k) :
    roll n q k t j d (weights n q k j s) =
      ∑ i ∈ range d, credit (count (t (j+i)) (weights n q k (j+i) s)) := by
  induction d generalizing j with
  | zero => simp [roll]
  | succ d ih =>
    rw [roll,update s hq hs (by omega),ih (by omega),sum_range_succ']
    simp only [Nat.add_zero,show ∀ i, j+1+i = j+(i+1) from fun i => by omega,add_comm]

def bill (n q k j d : ℕ) (s : Book) (t : ℕ → ℕ) :=
  roll n q k t j d (init n q k j s)

theorem bill_le {n q k j d : ℕ} (s : Book) (t : ℕ → ℕ) (hq : k ≤ q)
    (hs : ∀ b ∈ s, q+b.x+k ≤ n) (hj : j+d ≤ k) :
    bill n q k j d s t ≤ posterior n q k s t := by
  rw [bill,init_eq,block s t hq hs hj,posterior_eq]
  apply le_trans _ (sum_le_sum_of_subset (range_mono (by omega : j+d ≤ k+1)))
  rw [sum_range_add]
  exact Nat.le_add_left _ _

end Multi

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Multi.bill_le
