import ExtraLowerScales

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
namespace Track
variable {I A : Type} [DecidableEq I] {go : I → A → I} {f g : I → A → ℝ}
  {x y : I} {P Q L : List A} {n : ℕ} {B D : ℝ} {c : I → ℝ}


def Windows (go : I → A → I) (f g : I → A → ℝ) (n : ℕ) (c : I → ℝ) :=
  ∀ z L, L.length = n → Best go f z L → value go g z L ≤ n*c z

omit [DecidableEq I] in
theorem scan (hw : Windows go f g n c) (hg : ∀ z d, g z d ≤ B) (hb : 0 ≤ B)
    (hc : ∀ z, 0 ≤ c z) (hp : Best go f x P) :
    n * value go g x P ≤ n * value go (fun i _ => c i) x P + score go g x P n + loss B P n := by
  induction P generalizing x with
  | nil => simp [value,score,loss,count]
  | cons d P ih =>
    have ht : Best go f (go x d) P := Best.back (P:=[d]) hp
    have hf := fold go g x d P n
    rw [value,value]
    by_cases h : n ≤ (d::P).length
    · have hh := hw x _ (List.length_take_of_le h) (prefix_best hp n)
      linarith only [ih ht,hf,hh,loss_mono hb P d n]
    have he : ((d::P).take n) = d::P := List.take_of_length_le (le_of_not_ge h)
    rw [he] at hf
    rw [loss_step B (lt_of_not_ge h)]
    linarith only [ih ht,hf,bounded_value (go:=go) hg x (d::P),
      mul_nonneg (Nat.cast_nonneg n) (hc x)]

omit [DecidableEq I] in
theorem scan_closed
    (hs : ∀ U V, P = U++V → value go g (finish go x U) ((V++Q).take n) ≤ n*c (finish go x U)) :
    n * value go g x P + score go g (finish go x P) Q n ≤
      n * value go (fun i _ => c i) x P + score go g x (P++Q) n := by
  induction P generalizing x with
  | nil => simp [value,finish]
  | cons d P ih =>
    have ht := ih (x:=go x d) (fun U V h => hs (d::U) V (by rw [h]; rfl))
    have hf := fold go g x d (P++Q) n
    have hh : value go g x ((d::(P++Q)).take n) ≤ n*c x := hs [] (d::P) rfl
    rw [value,value,finish,List.cons_append]
    linarith only [ht,hf,hh]

omit [DecidableEq I] in
theorem good_turns (hw : Windows go f g n c) (hn : n ≤ P.length)
    (hp : ∀ U V, P = U++V → Best go f (finish go x U) (V++U))
    (he : finish go x P = x) (hn' : 0 < n) :
    value go g x P ≤ value go (fun i _ => c i) x P := by
  have hs (U V : List A) (h : P = U++V) :
      value go g (finish go x U) ((V++P).take n) ≤ n*c (finish go x U) := by
    have ht : n ≤ (V++U).length := by simpa [h,add_comm] using hn
    rw [h,← List.append_assoc,List.take_append_of_le_length ht]
    exact hw _ _ (List.length_take_of_le ht) (prefix_best (hp U V h) n)
  have hh := scan_closed hs
  rw [he,score_copy hn] at hh
  exact le_of_mul_le_mul_left (le_of_add_le_add_right hh) (Nat.cast_pos.mpr hn')

omit [DecidableEq I] in
theorem rotate (he : finish go x P = x)
    (hv : 0 < value go f x P)
    (hh : ∀ y U, U.length < P.length → finish go y U = y → value go f y U ≤ 0)
    (U V : List A) (h : P = U++V) : Best go f (finish go x U) (V++U) := by
  rw [h,finish_append] at he
  rw [h,value_append] at hv
  intro L hL hl
  rw [finish_append,he] at hl
  have hk := hh _ L (by simpa [h,add_comm] using hL) hl
  rw [value_append,he]
  linarith only [hk,hv]

end Track

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Track.scan
#print axioms Kasumi.Grid.Extra.Track.good_turns
#print axioms Kasumi.Grid.Extra.Track.rotate
