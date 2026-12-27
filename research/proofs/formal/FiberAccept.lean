import FiberActive

/-! A positive certificate can use an irrational value without storing it. Only the bracket and rational polynomials occur at run time. -/
namespace Kasumi.Fiber
open Cut Finset

open Filter
variable {n : ℕ} {I : Box ℚ} {x z : ℝ} {B : ℕ → Box ℚ}

abbrev System (n : ℕ) := List (Line ℚ n)
def Fits (L : System n) (x : ℝ) := Kind (L.map lr) x
def Solvable (L : System n) (I : Box ℚ) := ∃ x ∈ interval I, Fits L x

def constraints (L : System n) (I : Box ℚ) :=
  L.flatMap fun A => active I n (project (line A)).get
def accept (L : System n) (I : Box ℚ) := meet I (constraints L I)

theorem fits_cons (L : System n) (A : Line ℚ n) :
    Fits (A::L) x ↔ Positive (value (line A) x) ∧ Fits L x := by
  simp only [Fits,Kind,List.map_cons,List.forall_mem_cons,on_line,Positive,allowed]

theorem constraints_cons (L : System n) (A : Line ℚ n) :
    constraints (A::L) I = active I n (line A)++constraints L I := by
  simp [constraints,projected]

theorem consistent (L : System n) (hx : x ∈ interval I)
    (he : Zeros (constraints L I) x) : Fits L x := by
  induction L with
  | nil => simp [Fits,Kind]
  | cons A L ih =>
    rw [constraints_cons,append_zeros] at he
    exact (fits_cons ..).mpr ⟨supports _ hx he.1,ih he.2⟩

theorem stable (L : System n) (hf : Focus B z) (hp : Fits L z) :
    ∃ ps, Zeros ps z ∧ ∀ᶠ k in atTop, constraints L (B k)=ps := by
  induction L with
  | nil => exact ⟨[],by simp [Zeros],Eventually.of_forall fun _ => rfl⟩
  | cons A L ih =>
    rw [fits_cons] at hp
    obtain ⟨ps,he,hk⟩ := ih hp.2
    obtain ⟨qs,hd,hl⟩ := stabilizes _ hf hp.1
    refine ⟨qs++ps,(append_zeros ..).mpr ⟨hd,he⟩,?_⟩
    filter_upwards [hk,hl] with k h₁ h₂
    rw [constraints_cons,h₁,h₂]

theorem accept_sound (L : System n) (hi : I.1 ≤ I.2) (ht : accept L I=true) :
    Solvable L I := by
  obtain ⟨x,hx,he⟩ := meet_sound hi (ps:=constraints L I) ht
  exact ⟨x,hx,consistent _ hx he⟩

theorem accept_finds (L : System n) (hf : Focus B z) (hp : Fits L z) :
    ∀ᶠ k in atTop, accept L (B k)=true := by
  obtain ⟨ps,he,hk⟩ := stable _ hf hp
  filter_upwards [hk,meet_finds hf he] with k h₁ h₂
  rw [accept,h₁,h₂]

end Kasumi.Fiber
#print axioms Kasumi.Fiber.fits_cons
#print axioms Kasumi.Fiber.constraints_cons
#print axioms Kasumi.Fiber.consistent
#print axioms Kasumi.Fiber.stable
#print axioms Kasumi.Fiber.accept_sound
#print axioms Kasumi.Fiber.accept_finds
