import FiberFocus

/-! Either there is a solution at the limiting point and the common-root test eventually certifies it, or a padded matrix eventually excludes every point. This dichotomy does not assume strict feasibility. -/
namespace Kasumi.Fiber
open Cut Finset

open Filter
variable {n : ℕ} (L : System n) (I : Box ℚ) (start : ℕ)

def stage (start k : ℕ) := start+2^k

def localTest (I : Box ℚ) : Option Bool :=
  if reject L I then some false else if accept L I then some true else none

def attempt (k : ℕ) := localTest L (bis L I (stage start k))

variable (hi : I.1 ≤ I.2)
include hi
theorem step_valid {r : Bool} (hv : localTest L I=some r) :
    r=true ↔ Solvable L I := by
  unfold localTest at hv
  split_ifs at hv with hn hp
  · cases hv
    exact iff_of_false (by decide) (reject_sound _ hn)
  · cases hv
    exact iff_of_true rfl (accept_sound _ hi hp)

theorem attempt_valid (k : ℕ) {r : Bool} (h : attempt L I start k=some r) :
    r=true ↔ Solvable L I :=
  (step_valid _ _ (ordered L hi _) h).trans (invariant ..)

theorem terminates : ∃ k, (attempt L I start k).isSome=true := by
  obtain ⟨z,hz⟩ := concentrates L hi
  have ht := hz.select (stage start) (fun k => Nat.lt_two_pow_self.le.trans (Nat.le_add_left ..))
  by_cases hp : Fits L z
  · obtain ⟨k,hk⟩ := (accept_finds L ht hp).exists
    refine ⟨k,?_⟩
    rw [attempt,localTest]
    simp only [hk,if_true]
    split <;> rfl
  obtain ⟨k,hk⟩ := (reject_finds L ht hp).exists
  exact ⟨k, by rw [attempt,localTest,if_pos hk]; rfl⟩

end Kasumi.Fiber
#print axioms Kasumi.Fiber.step_valid
#print axioms Kasumi.Fiber.attempt_valid
#print axioms Kasumi.Fiber.terminates
