import ExtraLowerReverse

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Track
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}
  {p : Label h w} {d e : Dir} {L : List Dir} {n : ℕ}
variable {X Y d : ℝ} {m k : ℕ}
  (K : Kernel h w X Y d) (S : Finset (Label h w))

theorem march_sub (p i : Label h w) (e : Dir) :
    march p e - i = march (p-i) e := by
  rcases i with ⟨y,x⟩
  simp only [march,Prod.mk_sub_mk,add_sub_right_comm,Prod.fst_sub,Prod.snd_sub]

theorem send_signal (p : Label h w) (e : Dir) :
    send (K.H.atEdge S) (K.V.atEdge S) p e =
      signal (fun i => send K.H.weight K.V.weight (p-i) e) S := by
  cases e <;> simp [send,Wave.atEdge,signal,Prod.mk_sub_mk,neg_mul,
    sub_right_comm] <;>
    (apply sum_congr rfl; rintro ⟨y,x⟩ _; simp only [Prod.mk_sub_mk,sub_right_comm])

theorem value_signal (p : Label h w) (L : List Dir) :
    value march (send (K.H.atEdge S) (K.V.atEdge S)) p L =
      signal (fun i => value march (send K.H.weight K.V.weight) (p-i) L) S := by
  induction L generalizing p with
  | nil => simp [value,signal]
  | cons e L ih =>
    rw [value,send_signal,ih]
    simp only [signal,value,march_sub,add_mul,sum_add_distrib]

theorem chord_signal (p : Label h w) (u v : Dir) (m k : ℕ) :
    chord (K.H.atEdge S) (K.V.atEdge S) p u v m k =
      signal (fun i => chord K.H.weight K.V.weight (p-i) u v m k) S := by
  unfold chord
  rw [value_signal,value_signal]
  simp only [signal,div_mul_eq_mul_div,add_mul,sum_add_distrib,← sum_div]

def order (s t : Bool) (p : Label h w) : Equiv.Perm (Label h w) :=
  (Equiv.subLeft p).trans ((turn_turn s t).toPerm _)

def face (H V : Label h w → ℝ) (m k : ℕ) (p : Label h w) :=
  chord H V p .N .E m k / (m+k:ℕ)

theorem face_signal (hs : Mirror K.H.weight K.V.weight) (p : Label h w) (s t : Bool)
    (m k : ℕ) (hn : 0 < m+k) :
    chord (K.H.atEdge S) (K.V.atEdge S) p (vert s) (horz t) m k =
      ((m+k:ℕ):ℝ)*(tone s t * signal (fun i =>
        face K.H.weight K.V.weight m k (order s t p i)) S) := by
  rw [chord_signal]
  have hu : (0:ℝ) < (m+k:ℕ) := Nat.cast_pos.mpr hn
  unfold signal
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [hs.reflect]
  change _ = ((m+k:ℕ):ℝ) * (tone s t *
    (face K.H.weight K.V.weight m k (turn s t (p-i)) * _))
  unfold face
  push_cast at hu
  field_simp
  ring

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.chord_signal
#print axioms Kasumi.Grid.Extra.face_signal
