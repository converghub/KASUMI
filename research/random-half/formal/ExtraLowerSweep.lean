import ExtraLowerCases
import LargeLowerOdds

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Multi
open Cert


def times (a : ℕ) (s : Book) : Book := s.map fun b => ⟨b.x,a*b.w⟩

def stretch (a : ℕ) (r : Totals) : Totals :=
  ⟨a*r.lo,a*r.hi,a*r.count,a*r.cost⟩

theorem count_times (a t : ℕ) (s : Book) :
    count t (times a s) = stretch a (count t s) := by
  induction s with
  | nil => simp [times,stretch,count]
  | cons b s ih =>
    change join (item t ⟨b.x,a*b.w⟩) (count t (times a s)) = _
    rw [ih,count]
    simp only [item,stretch,join,mul_add,mul_assoc,mul_ite,mul_zero]

theorem credit_times (a : ℕ) (r : Totals) : credit (stretch a r) = a*credit r := by
  rcases eq_or_ne a 0 with h|h
  · simp [h,stretch,credit]
  have hp := Nat.pos_of_ne_zero h
  simp only [credit,stretch,mul_left_comm 2 a,Nat.mul_le_mul_left_iff hp,mul_ite,mul_zero]

def weights (n q k j : ℕ) (s : Book) := times (k.choose j) (sample (n-k) (q-j) s)

theorem weights_eq (n q k j : ℕ) (s : Book) (hj : j ≤ q) :
    weights n q k j s = s.map fun b =>
      ⟨b.x,b.w*(k.choose j*(n-k).choose (q+b.x-j))⟩ := by
  simp only [weights,times,sample,List.map_map,Function.comp_def,
    Nat.sub_add_comm hj,mul_left_comm (k.choose j)]

theorem posterior_eq (n q k : ℕ) (s : Book) (t : ℕ → ℕ) :
    posterior n q k s t = ∑ j ∈ range (k+1), credit (count (t j) (weights n q k j s)) := by
  simp only [posterior,weights,count_times,credit_times]

def advance (n q k j : ℕ) (s : Book) : Book := s.map fun b =>
  ⟨b.x,b.w*((k-j)*(q+b.x-j))/((j+1)*(n-(q+b.x)-k+(j+1)))⟩

theorem update {n q k j : ℕ} (s : Book) (hq : k ≤ q)
    (hs : ∀ b ∈ s, q+b.x+k ≤ n) (hj : j < k) :
    advance n q k j (weights n q k j s) = weights n q k (j+1) s := by
  rw [weights_eq _ _ _ _ _ (by omega),weights_eq _ _ _ _ _ (by omega)]
  simp only [advance,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro b hb
  have hn := hs b hb
  have h := Odds.next_step (show k ≤ q+b.x by omega) (show k ≤ n-(q+b.x) by omega) hj
  unfold Odds.atom at h
  rw [Nat.add_sub_of_le (by omega : q+b.x ≤ n)] at h
  rw [mul_assoc b.w,← h,← mul_assoc b.w,Nat.mul_div_cancel _ (by positivity)]

end Multi

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Multi.posterior_eq
#print axioms Kasumi.Grid.Extra.Multi.update
