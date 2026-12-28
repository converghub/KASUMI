import ExtraLowerTrack

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]


inductive Dir where
  | N | S | E | W

def dy : Dir → ℤ
  | .N => 1
  | .S => -1
  | _ => 0

def dx : Dir → ℤ
  | .E => 1
  | .W => -1
  | _ => 0

def net (q : Dir → ℤ) : List Dir → ℤ
  | [] => 0
  | d :: L => q d + net q L

def countSteps (q : Dir → ℤ) : List Dir → ℕ
  | [] => 0
  | d :: L => (q d).natAbs + countSteps q L

abbrev ny := countSteps dy
abbrev nx := countSteps dx

theorem count_net (q : Dir → ℤ) (L : List Dir) : (net q L).natAbs ≤ countSteps q L := by
  induction L with
  | nil => simp [net,countSteps]
  | cons d L ih =>
    rw [net,countSteps]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

def march (p : Label h w) (d : Dir) : Label h w := (p.1 + dy d,p.2 + dx d)

def point (h w : ℕ) [NeZero h] [NeZero w] (y x : ℤ) : Label h w := (y,x)

theorem march_point (y x : ℤ) (d : Dir) :
    march (point h w y x) d = point h w (y+dy d) (x+dx d) := by
  simp [march,point]

theorem march_end (p : Label h w) (L : List Dir) :
    Track.finish march p L = (p.1+net dy L,p.2+net dx L) := by
  induction L generalizing p with
  | nil => simp [Track.finish,net]
  | cons d L ih =>
    simp only [Track.finish,ih,march,net,Int.cast_add,add_assoc]

theorem tiny {n : ℕ} [NeZero n] {q : Dir → ℤ} {L : List Dir} (p : Fin n)
    (h₁ : countSteps q L < n) (h₂ : p+net q L = p) : net q L = 0 := by
  have hh : (net q L : Fin n) = 0 := add_left_cancel (h₂.trans (add_zero _).symm)
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((CharP.intCast_eq_zero_iff (Fin n) n _).mp hh)
    (by simpa using (count_net _ _).trans_lt h₁)

theorem no_turn {p : Label h w} {L : List Dir}
    (h₁ : ny L < h) (h₂ : nx L < w) (he : Track.finish march p L = p) :
    net dy L = 0 ∧ net dx L = 0 := by
  rw [march_end] at he
  exact ⟨tiny p.1 h₁ (congrArg Prod.fst he),tiny p.2 h₂ (congrArg Prod.snd he)⟩

def stepFee (a b : ℝ) (d : Dir) := a*(dy d).natAbs + b*(dx d).natAbs

theorem fee_sum (a b : ℝ) (p : Label h w) (L : List Dir) :
    Track.value march (fun _ d => stepFee a b d) p L = a*ny L+b*nx L := by
  induction L generalizing p with
  | nil => simp [Track.value,ny,nx,countSteps]
  | cons d L ih =>
    rw [Track.value,ih]
    simp only [ny,nx,countSteps,stepFee,Nat.cast_add]
    ring

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.no_turn
#print axioms Kasumi.Grid.Extra.fee_sum
