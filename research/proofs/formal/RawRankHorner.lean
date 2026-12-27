import RawRankTranslate
import ConditionDevices

/-! A pressure cut has one unknown coefficient. The others are rational and computed only once per cut. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}

noncomputable def reals := List.map (fun v : ℚ => (v:ℝ))

theorem cast_turn (w d : ℚ) (L : List ℚ) :
    reals (turn w d L)=turn (w:ℝ) (d:ℝ) (reals L) := by
  induction L generalizing d with
  | nil => rfl
  | cons y L ih =>
    rw [turn,show reals (y::L)=(y:ℝ)::reals L from rfl,turn]
    simp [reals,Rat.cast_sub,Rat.cast_mul] at ih ⊢
    exact ih y

theorem cast_move (w : ℚ) (L : List ℚ) :
    reals (move w L)=move (w:ℝ) (reals L) := by
  induction L with
  | nil => rfl
  | cons y L ih => rw [move,cast_turn,ih,show reals (y::L)=(y:ℝ)::reals L from rfl,move]

def fixedPart (o : PressureScan.Data) := (List.range o.n).reverse.map (newtonRow o)

theorem initial (ha : Pinned o A x) :
    sequence (A.points.map fun p => -p-3)=x::reals (fixedPart o) := by
  have hc : coeff (A.points.map fun p => -p-3)=coeffs A.points := by
    rw [coeff,List.map_map]
    simp [Function.comp_def]
  rw [sequence,List.length_map,ha.1,hc,descend,ha.2,final]
  congr 1
  rw [down,reals,fixedPart,List.map_map]
  refine List.map_congr_left ?_
  intro j hj
  rw [ha.2,fixed _ _ _ (List.mem_range.mp (List.mem_reverse.mp hj))]
  rfl

def translated (P : List ℚ) (w : ℚ) := turn (w+3) 0 (move (w+3) P)
def base (P : List ℚ) (w : ℚ) := (translated P w).headD 0
def slope (P : List ℚ) (w : ℚ) := (translated P w).tail

theorem affine (P : List ℚ) (w : ℚ) (x : ℝ) :
    turn ((w:ℝ)+3) x (move ((w:ℝ)+3) (reals P)) =
      (x+(base P w:ℝ))::reals (slope P w) := by
  rw [show (w:ℝ)+3=((w+3:ℚ):ℝ) by norm_cast,←cast_move,base,slope,translated]
  cases move (w+3) P with
  | nil => simp [reals,turn]
  | cons d L =>
    rw [show reals (d::L)=(d:ℝ)::reals L from rfl,turn,turn,List.headD_cons,List.tail_cons,
        cast_turn,Rat.cast_sub,Rat.cast_zero,Rat.cast_mul,zero_sub,←sub_eq_add_neg]

theorem at_edge (ha : Pinned o A x) (w : ℚ) :
    sequence (A.points.map fun p => (w:ℝ)-p)=
      (x+(base (fixedPart o) w:ℝ))::reals (slope (fixedPart o) w) := by
  have he := moves ((w:ℝ)+3) (A.points.map fun p => -p-3)
  have hf : (fun z : ℝ => (w:ℝ)+3+z) ∘ (fun p => -p-3)=(fun p => (w:ℝ)-p) := by
    funext p
    simp [Function.comp_def]
    ring
  rw [initial ha,move,List.map_map,hf] at he
  rw [←he,affine]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.cast_turn
#print axioms Kasumi.RawRank.cast_move
#print axioms Kasumi.RawRank.initial
#print axioms Kasumi.RawRank.affine
#print axioms Kasumi.RawRank.at_edge
