import WindowLists

/-! Each rank count is constant except for one possible increase on a strict ray. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {U V : List ℝ} {B : List Span} {l u : ℚ}
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y : ℝ}
variable {m n : ℕ} {I : Span}

inductive Event where
  | free
  | low (r : ℚ)
  | high (r : ℚ)
  deriving Repr, DecidableEq

def FreeAt (e : Event) (x : ℝ) :=
  match e with
  | .free => True
  | .low r => (r:ℝ) ≤ x
  | .high r => x ≤ (r:ℝ)

noncomputable def rise (e : Event) (x : ℝ) :=
  if @Decidable.decide (FreeAt e x) (Classical.propDecidable _) then 0 else 1

def event (c : ℚ) : List ℚ → Event
  | [] => .free
  | z::P => if z=0 then event c P else if 0<z then .low (-c) else .high (-c)

theorem at_zero (c : ℚ) (P : List ℚ) (x : ℝ) :
    changes (x+(c:ℝ)) (reals P) = changes 0 P + rise (event c P) x := by
  induction P with
  | nil => simp [changes,event,reals,rise,FreeAt]
  | cons z P ih =>
    change changes _ ((z:ℝ)::reals P)=_
    by_cases hz : z=0
    · simpa [changes,event,hz] using ih
    rw [take _ (Rat.cast_ne_zero.mpr hz),changes,if_neg hz,
      show changes (z:ℝ) (reals P)=changes z P from cast z P]
    have hp : x+(c:ℝ)<0 ↔ ¬((-c:ℚ):ℝ)≤x := by rw [Rat.cast_neg,not_le];constructor <;> intro h <;> linarith
    have hn : 0<x+(c:ℝ) ↔ ¬x≤((-c:ℚ):ℝ) := by rw [Rat.cast_neg,not_le];constructor <;> intro h <;> linarith
    rcases lt_or_gt_of_ne hz with h|h
    · have ht : (z:ℝ)<0 := by exact_mod_cast h
      simp only [event,hz,if_false,not_lt.mpr h.le,jump,ht,not_lt.mpr ht.le,hn,false_and,
        true_and,and_false,false_or,or_false,lt_self_iff_false,zero_add,rise,FreeAt,decide_eq_true_eq]
      split_ifs <;> omega
    have ht : 0<(z:ℝ) := by exact_mod_cast h
    simp only [event,hz,if_false,h,if_true,jump,ht,not_lt.mpr ht.le,hp,false_and,true_and,
      and_true,and_false,false_or,or_false,lt_self_iff_false,zero_add,rise,FreeAt,decide_eq_true_eq]
    split_ifs <;> omega

structure Profile where
  always : ℕ
  extra : Event
  deriving Repr, DecidableEq

def profile (P : List ℚ) (w : ℚ) (d : Bool) : Profile :=
  let Z := signs P w d
  ⟨changes 0 Z,event (base P w) Z⟩

theorem profile_exact (ha : Pinned o A x) (w : ℚ) (d : Bool) :
    let c := profile (fixedPart o) w d
    positive (A.points.map fun p => side p w d) = c.always + rise c.extra x := by
  simp only [profile,sign_count ha,at_zero]

end Kasumi.Window
#print axioms Kasumi.Window.at_zero
#print axioms Kasumi.Window.profile_exact
