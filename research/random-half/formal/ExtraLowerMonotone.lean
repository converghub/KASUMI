import ExtraLowerSwap

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Track
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}
  {p : Label h w} {d e : Dir} {L : List Dir} {n : ℕ}


theorem size_sum (L : List Dir) : ny L + nx L = L.length := by
  induction L with
  | nil => simp [ny,nx,countSteps]
  | cons d L ih =>
    suffices ny (d::L)+nx (d::L) = ny L+nx L+1 by rw [this,ih,List.length_cons]
    cases d <;> simp [ny,nx,countSteps,dy,dx] <;> omega

theorem no_flip (hc : bounded H V A) (ha : 0 ≤ A)
    (he : ∀ d, ((n-2:ℕ):ℝ)*A ≤ 2*stepFee R T d)
    (hl : (d::L).length ≤ n)
    (hb : Best march (reduced H V R T) p (d::L)) : opposite d ∉ L := by
  intro hm
  obtain ⟨J,K,hJ⟩ := List.append_of_mem hm
  rw [hJ] at hb hl
  have ht : J.length ≤ n-2 := by simp only [List.length_cons,List.length_append] at hl; omega
  have h : Best march (reduced H V R T) p ((d::J)++[opposite d]) :=
    Best.front (Q:=K) (by simpa using hb)
  exact no_pair hc ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) ha).trans (he d)) h

theorem straight (hc : bounded H V A) (ha : 0 ≤ A)
    (he : ∀ d, ((n-2:ℕ):ℝ)*A ≤ 2*stepFee R T d)
    (hl : L.length ≤ n)
    (hb : Best march (reduced H V R T) p L) (d : Dir) (hd : d ∈ L) : opposite d ∉ L := by
  induction L generalizing p with
  | nil => simp at hd
  | cons e L ih =>
    have ht := no_flip hc ha he hl hb
    rw [List.mem_cons] at hd
    rcases hd with rfl|hd
    · simp only [List.mem_cons,not_or]
      exact ⟨by cases d <;> simp [opposite],ht⟩
    rw [List.mem_cons,not_or]
    refine ⟨?_,ih (by simp only [List.length_cons] at hl; omega)
      (Best.back (P:=[e]) hb) hd⟩
    rintro rfl
    have hx : opposite (opposite d) = d := by cases d <;> rfl
    exact ht (hx.symm ▸ hd)

def vert : Bool → Dir
  | true => .N
  | false => .S

def horz : Bool → Dir
  | true => .E
  | false => .W

theorem quadrant (hc : bounded H V A) (ha : 0 ≤ A)
    (he : ∀ d, ((n-2:ℕ):ℝ)*A ≤ 2*stepFee R T d)
    (hl : L.length ≤ n)
    (hb : Best march (reduced H V R T) p L) :
    ∃ s t, ∀ d ∈ L, d = vert s ∨ d = horz t := by
  classical
  let s := decide (.N ∈ L)
  let t := decide (.E ∈ L)
  refine ⟨s,t,?_⟩
  rintro (_|_|_|_) hd
  · left
    simp [s,hd,vert]
  · left
    have hu : Dir.N ∉ L := straight hc ha he hl hb .S hd
    simp [s,hu,vert]
  · right
    simp [t,hd,horz]
  right
  have hu : Dir.E ∉ L := straight hc ha he hl hb .W hd
  simp [t,hu,horz]

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.quadrant
