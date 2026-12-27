import RawRankFactor

/-! Translation in Horner form. An arbitrary additional factor is translated together with all existing roots. -/
namespace Kasumi.RawRank
variable {s t x y z q : ℝ} {A B : List ℝ} {n k : ℕ}

def turn {F : Type} [Ring F] (q x : F) : List F → List F
  | [] => [x]
  | y::A => (x-q*y)::turn q y A

def move {F : Type} [Ring F] (q : F) : List F → List F
  | [] => []
  | x::A => turn q x (move q A)

theorem turn_eq (q x : ℝ) (A : List ℝ) : turn q x A=slide q x A := by
  induction A generalizing x with
  | nil => rfl
  | cons y A ih => rw [turn,slide,ih]

theorem commute (q t x y : ℝ) (A : List ℝ) :
    slide q (x-t*y) (slide t y A) = slide t (x-q*y) (slide q y A) := by
  induction A generalizing x y with
  | nil => simp only [slide];congr 1;ring
  | cons z A ih => simp only [slide,ih];congr 1;ring

theorem translate (q t x : ℝ) (A : List ℝ) :
    move q (slide t x A)=slide (q+t) x (move q A) := by
  induction A generalizing x with
  | nil => rfl
  | cons y A ih =>
    rw [slide,move,turn_eq,ih,move,turn_eq]
    have h := commute q (q+t) (x+q*y) y (move q A)
    rwa [show x+q*y-(q+t)*y=x-t*y by ring,add_sub_cancel_right] at h

theorem moves (q : ℝ) (A : List ℝ) :
    move q (sequence A)=sequence (A.map (fun x => q+x)) := by
  induction A with
  | nil => rfl
  | cons t A ih =>
    rw [List.map_cons,factor,factor,←ih]
    have ha : ∀ x : ℝ, ∀ B : List ℝ, B≠[] → bump x B=slide x 0 B := by
      intro x B h
      cases B with
      | nil => contradiction
      | cons z B => simp [bump,slide]
    have hn (B : List ℝ) : sequence B≠[] := by
      obtain ⟨z,hz,_⟩ := seq_nonzero B
      exact List.ne_nil_of_mem hz
    rw [ha _ _ (hn A),translate,ha _ _ (ih.symm ▸ hn _)]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.turn_eq
#print axioms Kasumi.RawRank.commute
#print axioms Kasumi.RawRank.translate
#print axioms Kasumi.RawRank.moves
