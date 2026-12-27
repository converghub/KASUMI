import RawRankHorner
import RawRankPositive

/-! Right and left counts with strict cuts, so an endpoint atom is never thrown away. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}

def marks : List ℚ → List ℚ
  | [] => []
  | w::P => w::(marks P).map Neg.neg

theorem marks_cast (P : List ℚ) : stripe (reals P)=reals (marks P) := by
  induction P with
  | nil => rfl
  | cons w P ih =>
    rw [show reals (w::P)=(w:ℝ)::reals P from rfl,stripe,ih,marks]
    simp [flip,reals,List.map_map,Function.comp_def]

def signs (P : List ℚ) (w : ℚ) (right : Bool) :=
  if right then (marks (slope P w)).map Neg.neg else slope P w

noncomputable def side (p : ℝ) (w : ℚ) (right : Bool) := if right then p-w else w-p

theorem sign_count (ha : Pinned o A x) (w : ℚ) (b : Bool) :
    positive (A.points.map fun p => side p w b) =
      changes (x+(base (fixedPart o) w:ℝ)) (reals (signs (fixedPart o) w b)) := by
  rw [←count]
  cases b with
  | false =>
    change changes 0 (sequence (A.points.map fun p => (w:ℝ)-p))=_
    rw [at_edge ha,first];rfl
  | true =>
    have he : A.points.map (fun p => side p w true)=flip (A.points.map fun p => (w:ℝ)-p) := by
      simp [side,flip,List.map_map,Function.comp_def]
    rw [he,reflected,at_edge ha,stripe,first,marks_cast]
    simp [flip,signs,reals,List.map_map,Function.comp_def]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.marks_cast
#print axioms Kasumi.RawRank.sign_count
