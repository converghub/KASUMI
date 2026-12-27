import FiberZeros
import FiberSign

/-! A common root can be the sole feasible point. If the root is multiple, descent to the common zeros with the derivative retains it and eventually exposes a change of sign. -/
namespace Kasumi.Fiber
open Cut Finset

open Set Filter Topology
def touch (I : Box ℚ) : ℕ → Pol → Bool
  | 0, p => crossing p I
  | n+1, p =>
    let r := trim p
    crossing r I || touch I n (common r (slope r))

def meet (I : Box ℚ) (ps : List Pol) : Bool :=
  let r := joint ps
  touch I r.length r

variable {p : Pol} {I : Box ℚ} {z : ℝ} {B : ℕ → Box ℚ}

theorem touch_sound (hi : I.1 ≤ I.2) (n : ℕ) (ht : touch I n p=true) :
    ∃ x ∈ interval I, E p x=0 := by
  induction n generalizing p with
  | zero => exact detected hi ht
  | succ n ih =>
    rw [touch,Bool.or_eq_true] at ht
    rcases ht with hx|hx
    · obtain ⟨x,hm,hz⟩ := detected hi hx
      exact ⟨x,hm,(trimmed p x).symm.trans hz⟩
    obtain ⟨x,hm,hz⟩ := ih hx
    exact ⟨x,hm,(trimmed p x).symm.trans ((common_at _ _ _).mp hz).1⟩

theorem touch_finds (h : Focus B z) (n : ℕ) (hn : p.length ≤ n) (he : E p z=0) :
    ∀ᶠ k in atTop, touch (B k) n p=true := by
  induction n generalizing p with
  | zero =>
    obtain rfl : p=[] := List.length_eq_zero_iff.mp (by omega)
    simp [touch,crossing,Q]
  | succ n ih =>
    have hz := (trimmed p z).trans he
    have hb := (trim_len p).trans hn
    simp only [touch,Bool.or_eq_true]
    cases hq : trim p with
    | nil => simp [crossing,Q]
    | cons a q =>
      have ha := head_ne hq
      rw [hq] at hb hz
      cases q with
      | nil => simp [E,ha] at hz
      | cons b r =>
        by_cases hd : E (slope (a::b::r)) z=0
        · have hL : leading (slope (a::b::r)) := by
            rw [slope,leading]
            exact mul_ne_zero ha (by positivity)
          have hh := (common_length (a::b::r) _).2 hL
          rw [slope_length] at hh
          exact (ih (hh.trans (by omega)) ((common_at ..).mpr ⟨hz,hd⟩)).mono fun _ hm => Or.inr hm
        exact (simple_root h hz hd).mono fun _ hm => Or.inl hm

theorem meet_sound {ps : List Pol} (hi : I.1 ≤ I.2) (ht : meet I ps=true) :
    ∃ x ∈ interval I, ∀ p ∈ ps, E p x=0 := by
  obtain ⟨x,hx,hy⟩ := touch_sound hi (joint ps).length (p:=joint ps) ht
  exact ⟨x,hx,(joint_at ..).mp hy⟩

theorem meet_finds (h : Focus B z) {ps : List Pol} (he : ∀ p ∈ ps, E p z=0) :
    ∀ᶠ k in atTop, meet (B k) ps=true :=
  touch_finds h (joint ps).length le_rfl ((joint_at ..).mpr he)

end Kasumi.Fiber
#print axioms Kasumi.Fiber.touch_sound
#print axioms Kasumi.Fiber.touch_finds
#print axioms Kasumi.Fiber.meet_sound
#print axioms Kasumi.Fiber.meet_finds
