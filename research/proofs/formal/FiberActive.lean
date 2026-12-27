import FiberPivot
import FiberTouch

namespace Kasumi.Fiber
open Cut Finset

open Filter
variable {n : ℕ} {I : Box ℚ} {x z : ℝ} {B : ℕ → Box ℚ}

def active (I : Box ℚ) : (n : ℕ) → PM n → List Pol
  | 0, _ => []
  | n+1, A =>
    if bright (first A) I then active I n (project (reduce A)).get
    else vanish A ++ active I n (rest A)

def Zeros (ts : List Pol) (x : ℝ) := ∀ p ∈ ts, E p x=0

theorem append_zeros (ps qs : List Pol) :
    Zeros (ps++qs) x ↔ Zeros ps x ∧ Zeros qs x := by
  simp only [Zeros,List.forall_mem_append]

theorem supports (A : PM n) (hx : x ∈ interval I) (h : Zeros (active I n A) x) :
    Positive (value A x) := by
  induction n with
  | zero => exact positive_zero _
  | succ n ih =>
    rw [active,projected] at h
    split at h
    · rename_i ht
      exact (remove_pos (bright_pos ht hx)).mpr (ih _ h)
    obtain ⟨ha,hb⟩ := (append_zeros ..).mp h
    have hv := ha _ List.mem_cons_self
    exact (remove_zero hv).mpr ⟨ha,ih _ hb⟩

theorem stabilizes (A : PM n) (hf : Focus B z) (hp : Positive (value A z)) :
    ∃ ps, Zeros ps z ∧ ∀ᶠ k in atTop, active (B k) n A=ps := by
  induction n with
  | zero => exact ⟨[],by simp [Zeros],Eventually.of_forall fun _ => rfl⟩
  | succ n ih =>
    have hh : 0 ≤ E (first A) z := diagonal hp
    rcases hh.eq_or_lt with hz|hz
    · obtain ⟨ha,ht⟩ := (remove_zero hz.symm).mp hp
      obtain ⟨ps,he,hk⟩ := ih _ ht
      refine ⟨vanish A++ps,(append_zeros ..).mpr ⟨ha,he⟩,?_⟩
      filter_upwards [hk] with k hv
      have hn : ¬ bright (first A) (B k)=true := fun h => hz.not_lt (bright_pos h (hf.covers k))
      rw [active,if_neg hn,hv]
    have hred := (remove_pos hz).mp hp
    obtain ⟨ps,he,hk⟩ := ih _ hred
    refine ⟨ps,he,?_⟩
    filter_upwards [hk,bright_eventual _ hf hz] with k hv hb
    rw [active,if_pos hb,projected,hv]

end Kasumi.Fiber
#print axioms Kasumi.Fiber.append_zeros
#print axioms Kasumi.Fiber.supports
#print axioms Kasumi.Fiber.stabilizes
