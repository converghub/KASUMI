import ExtraLowerRoute

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Track
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}
  {p : Label h w} {d e : Dir} {L : List Dir} {n : ℕ}
variable {s t : Bool} {m k : ℕ}

structure Mirror (H V : Label h w → ℝ) : Prop where
  hEven : ∀ y x, H (-y,x) = H (y,x)
  vEven : ∀ y x, V (y,-x) = V (y,x)
  hOdd : ∀ y x, H (y,1-x) = -H (y,x)
  vOdd : ∀ y x, V (1-y,x) = -V (y,x)

def shade {l : ℕ} [NeZero l] (s : Bool) (x : Fin l) := if s then x else 1-x
def turn (s t : Bool) (p : Label h w) : Label h w := (shade s p.1,shade t p.2)
def tone (s t : Bool) : ℝ := if s=t then 1 else -1

theorem turn_turn (s t : Bool) : Function.Involutive (turn (h:=h) (w:=w) s t) := by
  intro p
  cases s <;> cases t <;> simp [turn,shade]

theorem turn_y (s t : Bool) (p : Label h w) :
    turn s t (march p (vert s)) = march (turn s t p) .N := by
  cases s <;> simp [vert,turn,shade,march,dy,dx,← sub_eq_add_neg]
  abel

theorem turn_x (s t : Bool) (p : Label h w) :
    turn s t (march p (horz t)) = march (turn s t p) .E := by
  cases t <;> simp [horz,turn,shade,march,dy,dx,← sub_eq_add_neg]
  abel

namespace Mirror
variable (u : Mirror H V)
include u

theorem y (p : Label h w) (s t : Bool) :
    send H V p (vert s) = tone s t * send H V (turn s t p) .N := by
  have hx : H (1-p.1,p.2) = H (p.1-1,p.2) := by rw [← neg_sub,u.hEven]
  cases s <;> cases t <;> simp [turn,tone,shade,vert,send,u.hOdd,hx]

theorem x (p : Label h w) (s t : Bool) :
    send H V p (horz t) = tone s t * send H V (turn s t p) .E := by
  have hx : V (p.1,1-p.2) = V (p.1,p.2-1) := by rw [← neg_sub,u.vEven]
  cases s <;> cases t <;> simp [turn,tone,shade,horz,send,u.vOdd,hx]

omit u in
theorem arc (p : Label h w) (s t : Bool) (d e : Dir)
    (hm : ∀ p : Label h w, turn s t (march p d) = march (turn s t p) e)
    (hf : ∀ p, send H V p d = tone s t * send H V (turn s t p) e)
    (m : ℕ) (P Q : List Dir)
    (hPQ : ∀ p, value march (send H V) p P =
      tone s t * value march (send H V) (turn s t p) Q) :
    value march (send H V) p (List.replicate m d ++ P) =
      tone s t * value march (send H V) (turn s t p) (List.replicate m e ++ Q) := by
  induction m generalizing p with
  | zero => simpa using hPQ p
  | succ m ih =>
    simp only [List.replicate_succ,List.cons_append,value,ih,hf,hm,mul_add]

theorem reflect (p : Label h w) (s t : Bool) (m k : ℕ) :
    chord H V p (vert s) (horz t) m k = tone s t * chord H V (turn s t p) .N .E m k := by
  have hy (p : Label h w) := u.y p s t
  have hx (p : Label h w) := u.x p s t
  have h1 (p : Label h w) : value march (send H V) p [] =
      tone s t * value march (send H V) (turn s t p) [] := by simp [value]
  have h2 := arc p s t _ _ (turn_y s t) hy m
    (fun p => by simpa using arc p s t _ _ (turn_x s t) hx k [] [] h1)
      (P:=List.replicate k (horz t)) (Q:=List.replicate k .E)
  have h3 := arc p s t _ _ (turn_x s t) hx k
    (fun p => by simpa using arc p s t _ _ (turn_y s t) hy m [] [] h1)
      (P:=List.replicate m (vert s)) (Q:=List.replicate m .N)
  unfold chord elbow
  rw [h2,h3]
  ring

end Mirror

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Mirror.reflect
