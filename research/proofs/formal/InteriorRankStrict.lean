import InteriorRankRoots
import InteriorRankChord

/-! The two boundary differences have opposite directions. The first one is strictly smaller in magnitude than its neighbor, even if roots coincide within either list. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

theorem back_form (U : List ℝ) : back U=(-1)^U.length * prodP (U.map loc) := by
  induction U with
  | nil => simp [back,prodP]
  | cons a U ih =>
    rw [back,ih,List.length_cons,List.map_cons,prodP,mirror_twice,pow_succ]
    ring

theorem equal_chord (h : moments f=moments g) (a b : ℝ) :
    chord (back (List.ofFn f)) a b=chord (back (List.ofFn g)) a b := by
  obtain ⟨z,hz⟩ := root_level h
  refine chord_level (a:=(-1)^n*z) ?_ a b
  rw [back_form,back_form,List.length_ofFn,List.length_ofFn,←mul_sub,
    show prodP ((List.ofFn f).map loc)-prodP ((List.ofFn g).map loc)=C z from hz,map_mul]
  simp

theorem second_crosses (h : a<c) (h' : c≤d) (hv : ∀ z∈V, d≤z)
    (he : chord (back (c::d::V)) a b=0) : d<b := by
  by_contra! hb
  have hl : ∀ z∈d::V, d≤z := by simpa only [List.forall_mem_cons,le_refl,true_and]
  have hh := chord_positive (U:=d::V) (x:=a) (y:=b) (by simp)
    (fun z hz => h.trans_le (h'.trans (hl z hz))) (fun z hz => hb.trans (hl z hz))
  rw [chord_next] at he
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hh)
    (left_closed (fun z hz => hb.trans (hl z hz)))).ne' he

theorem missing_length (h : a<c) (h' : c≤d) (hb : d<b) (hu : U≠[]) (hx : ∀ z∈U, b≤z)
    (he : chord (back (a::b::U)) c d=0) : c-a<b-d := by
  have hh : ∀ z∈U, d<z := fun z hz => hb.trans_le (hx z hz)
  have hp := chord_positive hu (x:=c) (y:=d) (fun z hz => h'.trans_lt (hh z hz))
    (fun z hz => (hh z hz).le)
  have he' : (a+b-c-d)*(back U).eval d =
      (c-a)*(b-c)*chord (back U) c d := by
    rw [chord_next,chord_next,back_eval] at he
    linear_combination he
  have hl : 0<(a+b-c-d)*(back U).eval d :=
    he'.symm ▸ mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr (h'.trans_lt hb))) hp
  have : 0<a+b-c-d := pos_of_mul_pos_left hl (left_positive hh).le
  linarith only [this]

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.back_form
#print axioms Kasumi.InteriorRank.equal_chord
#print axioms Kasumi.InteriorRank.second_crosses
#print axioms Kasumi.InteriorRank.missing_length
