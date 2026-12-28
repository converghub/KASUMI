import ExtraLowerSymmetry

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Track
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}
  {p : Label h w} {d e : Dir} {L : List Dir} {n : ℕ}


theorem turnback (H V : Label h w → ℝ) (p : Label h w) (L : List Dir) :
    value march (send H V) (finish march p L) (L.reverse.map opposite) =
      -value march (send H V) p L ∧
    finish march (finish march p L) (L.reverse.map opposite) = p := by
  induction L generalizing p with
  | nil => simp [finish,value]
  | cons d L ih =>
    obtain ⟨ht,he⟩ := ih (march p d)
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,finish,
      value_append,finish_append,ht,he,value,around,reverse_pay]
    constructor <;> first | rfl | ring

theorem elbow_end (p : Label h w) (m k : ℕ) :
    finish march p (elbow .N .E m k) = (p.1+m,p.2+k) ∧
    finish march p (elbow .E .N k m) = (p.1+m,p.2+k) := by
  have hv (p : Label h w) (m : ℕ) :
      finish march p (List.replicate m .N) = (p.1+m,p.2) := by
    induction m generalizing p with
    | zero => simp [finish]
    | succ m ih =>
      rw [List.replicate_succ,finish,ih]
      simp [march,dy,dx]
      abel
  have hh (p : Label h w) (k : ℕ) :
      finish march p (List.replicate k .E) = (p.1,p.2+k) := by
    induction k generalizing p with
    | zero => simp [finish]
    | succ k ih =>
      rw [List.replicate_succ,finish,ih]
      simp [march,dy,dx]
      abel
  simp [elbow,finish_append,hv,hh]

def offset (m k : ℕ) (p : Label h w) : Label h w := turn false false (p.1+m,p.2+k)

theorem offset_twice (m k : ℕ) : Function.Involutive (offset (h:=h) (w:=w) m k) := by
  intro p
  ext1 <;> simp [offset,turn,shade] <;> abel

theorem Mirror.skew (u : Mirror H V) (m k : ℕ) (p : Label h w) :
    chord H V (offset m k p) .N .E m k = -chord H V p .N .E m k := by
  have h1 := u.reflect (p.1+m,p.2+k) false false m k
  simp only [tone,if_true,one_mul,vert,horz] at h1
  have h2 := (turnback H V p (elbow .N .E m k)).1
  have h3 := (turnback H V p (elbow .E .N k m)).1
  rw [(elbow_end p m k).1] at h2
  rw [(elbow_end p m k).2] at h3
  simp only [elbow,List.reverse_append,List.reverse_replicate,List.map_append,
    List.map_replicate,opposite] at h2 h3
  rw [offset,← h1]
  unfold chord elbow
  rw [h2,h3]
  ring

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.offset_twice
#print axioms Kasumi.Grid.Extra.Mirror.skew
