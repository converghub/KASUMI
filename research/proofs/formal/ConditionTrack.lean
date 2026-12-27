import ConditionStage
import ConditionBoxes

/-! Closed halves preserve the existence of a simultaneous witness. Equality is always retained. -/
namespace Kasumi.Condition
open Cut Fiber

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {W : ℚ → Ordering}

def Leads (L : System n) (S : List Band) (W : ℚ → Ordering) : Prop :=
  ∀ x : ℚ, Statement (Allow L S) x (W x)

theorem routed (hw : RightWay L S) : Leads L S (route L S) := by
  intro x
  rw [←route_cast]
  exact directs hw x

theorem contract (h : Leads L S W) (I : Box ℚ) :
    Possible L S (halve W I) ↔ Possible L S I := by
  have hp := h (mid I)
  have hm : (↑(mid I):ℝ)=((I.1:ℝ)+I.2)/2 := by simp [mid]
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨x,?_,hy⟩
    unfold Fiber.interval halve at hx
    split at hx <;> simp only [Fiber.interval,Set.mem_Icc] at hx ⊢ <;>
      constructor <;> linarith only [hx.1,hx.2,hm]
  rintro ⟨x,hx,hy⟩
  cases he : W (mid I) with
  | lt =>
    rw [he] at hp
    rw [halve,he,if_pos (by decide)]
    exact ⟨x,⟨(hp x hy).le,hx.2⟩,hy⟩
  | eq =>
    rw [he] at hp
    rw [halve,he,if_neg (by decide)]
    exact ⟨(↑(mid I):ℝ),⟨by change (I.1:ℝ) ≤ ↑(mid I); linarith only [hm,hx.1,hx.2],le_rfl⟩,hp⟩
  | gt =>
    rw [he] at hp
    rw [halve,he,if_neg (by decide)]
    exact ⟨x,⟨hx.1,(hp x hy).le⟩,hy⟩

theorem traveled (h : Leads L S W) (I : Box ℚ) (k : ℕ) :
    Possible L S (steps W I k) ↔ Possible L S I := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps_succ,contract h,ih]

theorem included (W : ℚ → Ordering) (hi : I.1 ≤ I.2) (k : ℕ) :
    interval (steps W I k) ⊆ interval I := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    rw [steps_succ]
    have h := halves W (proper W hi k)
    exact Set.Subset.trans (Set.Icc_subset_Icc (by exact_mod_cast h.1) (by exact_mod_cast h.2.2.1)) ih

end Kasumi.Condition
#print axioms Kasumi.Condition.routed
#print axioms Kasumi.Condition.contract
#print axioms Kasumi.Condition.traveled
#print axioms Kasumi.Condition.included
