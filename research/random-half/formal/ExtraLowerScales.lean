import ExtraLowerShorten

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
namespace Track
variable {I A : Type} [DecidableEq I] {go : I → A → I} {f g : I → A → ℝ}
  {x y : I} {P Q L : List A} {n : ℕ} {B D : ℝ} {c : I → ℝ}


def score (go : I → A → I) (g : I → A → ℝ) (x : I) (P : List A) (n : ℕ) :=
  ∑ i ∈ range n, value go g x (P.take i)

omit [DecidableEq I] in
theorem fold (go : I → A → I) (g : I → A → ℝ) (x : I) (d : A) (P : List A) (n : ℕ) :
    n*g x d + score go g (go x d) P n =
      score go g x (d::P) n + value go g x ((d::P).take n) := by
  unfold score
  rw [← sum_range_succ, sum_range_succ']
  simp only [List.take_succ_cons,List.take_zero,value,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul,add_zero]

omit [DecidableEq I] in
theorem bounded_value (hg : ∀ z d, g z d ≤ B) (x : I) (P : List A) :
    value go g x P ≤ P.length*B := by
  induction P generalizing x with
  | nil => simp [value]
  | cons d P ih =>
    rw [value,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hg x d,ih (go x d)]

omit [DecidableEq I] in
theorem sum_index (B : ℝ) (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)*B) = n*(n-1:ℝ)*B/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

omit [DecidableEq I] in
theorem score_le (hg : ∀ z d, g z d ≤ B) (hb : 0 ≤ B) (x : I) (P : List A) (n : ℕ) :
    score go g x P n ≤ n*(n-1:ℝ)*B/2 := by
  rw [← sum_index]
  apply sum_le_sum
  intro i _
  exact (bounded_value hg _ _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (List.length_take_le ..)) hb)

omit [DecidableEq I] in
theorem prefix_best (hp : Best go f x P) (n : ℕ) : Best go f x (P.take n) :=
  Best.front (Q:=P.drop n) (by rw [List.take_append_drop]; exact hp)

omit [DecidableEq I] in
theorem score_copy (hn : n ≤ P.length) (go : I → A → I) (g : I → A → ℝ) (x : I) :
    score go g x (P++Q) n = score go g x P n := by
  unfold score
  apply sum_congr rfl
  intro i hi
  rw [List.take_append_of_le_length ((mem_range.mp hi).le.trans hn)]

omit [DecidableEq I] in
theorem copy (hn : n ≤ P.length) (go : I → A → I) (g : I → A → ℝ) (x : I) (W : List A) :
    value go g x ((W++P++Q).take n) = value go g x ((W++P).take n) := by
  rw [List.take_append_of_le_length (show n ≤ (W++P).length by simp only [List.length_append]; omega)]

def count (P : List A) (n : ℕ) : ℝ :=
  (min P.length (n-1):ℕ)

omit [DecidableEq I] in
theorem count_mono (P : List A) (d : A) (n : ℕ) :
    count P n ≤ count (d::P) n := by
  unfold count
  exact Nat.cast_le.mpr (by simp only [List.length_cons]; omega)

omit [DecidableEq I] in
theorem count_nonneg (P : List A) (n : ℕ) : 0 ≤ count P n := Nat.cast_nonneg _

def loss (B : ℝ) (P : List A) (n : ℕ) := count P n*(count P n+1)*B/2

omit [DecidableEq I] in
theorem loss_mono (hb : 0 ≤ B) (P : List A) (d : A) (n : ℕ) :
    loss B P n ≤ loss B (d::P) n := by
  unfold loss
  have ha := count_nonneg P n
  have ht := count_mono P d n
  gcongr
  exact ha.trans ht

omit [DecidableEq I] in
theorem loss_le (hb : 0 ≤ B) (P : List A) (hn : 0 < n) :
    loss B P n ≤ n*(n-1:ℝ)*B/2 := by
  have h0 : count P n ≤ n-1 := by
    unfold count
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hn]
    exact Nat.cast_le.mpr (min_le_right _ _)
  have h1 : count P n + 1 ≤ n := by linarith only [h0]
  have h2 := count_nonneg P n
  unfold loss
  rw [mul_comm (count P n)]
  gcongr

omit [DecidableEq I] in
theorem loss_step (B : ℝ) {d : A} (ht : (d::P).length < n) :
    loss B (d::P) n = loss B P n + (d::P).length*B := by
  unfold loss count
  rw [min_eq_left (Nat.le_sub_one_of_lt ht),min_eq_left
    (show P.length ≤ n-1 by simp only [List.length_cons] at ht; omega),List.length_cons]
  push_cast
  ring

end Track

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Track.fold
#print axioms Kasumi.Grid.Extra.Track.score_le
#print axioms Kasumi.Grid.Extra.Track.loss_step
