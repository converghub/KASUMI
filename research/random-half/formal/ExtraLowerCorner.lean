import ExtraLowerMonotone

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Track
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}
  {p : Label h w} {d e : Dir} {L : List Dir} {n : ℕ}


def elbow (d e : Dir) (m n : ℕ) := List.replicate m d ++ List.replicate n e

def chord (H V : Label h w → ℝ) (p : Label h w) (d e : Dir) (m n : ℕ) :=
  (value march (send H V) p (elbow d e m n) +
    value march (send H V) p (elbow e d n m))/2

theorem chord_comm (H V : Label h w → ℝ) (p : Label h w) (d e : Dir) (m n : ℕ) :
    chord H V p d e m n = chord H V p e d n m := by
  rw [chord,chord,add_comm]

theorem chord_more (hc : bounded H V A) (p : Label h w) (d e : Dir) (m n : ℕ) :
    send H V p d + chord H V (march p d) d e m n ≤
      chord H V p d e (m+1) n + n*A/2 := by
  have ht := cross hc p d (List.replicate n e)
  rw [List.length_replicate] at ht
  unfold chord elbow
  simp only [List.replicate_succ,List.cons_append,value,value_append,shift_end]
  linarith only [ht]

theorem chord_value (hc : bounded H V A) (p : Label h w)
    {s t : Bool} (hl : ∀ d ∈ L, d = vert s ∨ d = horz t) :
    value march (send H V) p L ≤
      chord H V p (vert s) (horz t) (ny L) (nx L) + ny L*nx L*A/2 := by
  induction L generalizing p with
  | nil => simp [chord,elbow,ny,nx,countSteps,value]
  | cons d L ih =>
    have ht := ih (march p d) (fun d hd => hl d (List.mem_cons_of_mem _ hd))
    rw [value]
    rcases hl d (List.mem_cons_self ..) with rfl|rfl
    · have hy : ny (vert s::L) = ny L+1 := by cases s <;> simp [ny,countSteps,vert,dy,add_comm]
      have hx : nx (vert s::L) = nx L := by cases s <;> simp [nx,countSteps,vert,dx]
      rw [hy,hx]
      push_cast
      linarith only [ht,chord_more hc p (vert s) (horz t) (ny L) (nx L)]
    have hy : ny (horz t::L) = ny L := by cases t <;> simp [ny,countSteps,horz,dy]
    have hx : nx (horz t::L) = nx L+1 := by cases t <;> simp [nx,countSteps,horz,dx,add_comm]
    rw [hy,hx,chord_comm]
    rw [chord_comm] at ht
    push_cast
    linarith only [ht,chord_more hc p (horz t) (vert s) (nx L) (ny L)]

def billRate (m n : ℕ) (A U V : ℝ) := U*m+V*n-m*n*A/2

def Covers (H V : Label h w → ℝ) (n : ℕ) (A U Y : ℝ) (c : Label h w → ℝ) :=
  ∀ (p : Label h w) (s t : Bool) (m k : ℕ), m+k=n →
    chord H V p (vert s) (horz t) m k ≤ billRate m k A U Y + n*c p

theorem windows {c : Label h w → ℝ}
    (hc : bounded H V A) (ha : 0 ≤ A)
    (he : ∀ d, ((n-2:ℕ):ℝ)*A ≤ 2*stepFee R T d)
    (hv : Covers H V n A (R-a) (T-b) c) :
    Windows march (reduced H V R T) (reduced H V (R-a) (T-b)) n c := by
  intro p L hl hb
  obtain ⟨s,t,ht⟩ := quadrant hc ha he hl.le hb
  have h1 := chord_value hc p ht
  have h2 := hv p s t (ny L) (nx L) ((size_sum L).trans hl)
  rw [reduced_sum]
  unfold billRate at h2
  linarith only [h1,h2]

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.chord_value
#print axioms Kasumi.Grid.Extra.windows
