import PressureExactComponents
import PressureExact

/-! The component version is extensionally identical to the block version at every rational sample, yielding the same report. It needs just one ordinary pressure solve per evaluation. -/
namespace Kasumi.PressureExact
open Finset PressureWork

variable {V E : Type*} [Fintype V]

theorem flip_weights (s t z : Vec V) : sqN (s-t) z= -sqN (t-s) z := by
  simp only [sqN,bil_sum,Pi.sub_apply,←sum_neg_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

variable [Fintype E] [DecidableEq V] {a : Data V E} (l : Labels a) (c : Engine a)

def fastTable (t : ℚ) :=
  if t=0 then shiftedTable l c a.s₀ a.s₁
  else if t=1 then shiftedTable l c a.s₁ a.s₀
  else baseTable c (storage a t)

def evaluate (t : ℚ) (z : QVec V) : Reading := ⟨workQ c t z,speedQ a z⟩

def quick (t : ℚ) : Reading :=
  let table := fastTable l c t
  evaluate c t table.get

theorem readings_equal (t : ℚ) (x y : QVec V)
    (he : dot V (embed x) (B (first a) (embed a.u))=dot V (embed y) (B (first a) (embed a.u)))
    (hd : sqN ((last a).s-(first a).s) (embed x)=sqN ((last a).s-(first a).s) (embed y)) :
    evaluate c t x=evaluate c t y := by
  have hw : innerQ x (netQ c a.u)=innerQ y (netQ c a.u) := by
    apply Rat.cast_injective (α:=ℝ)
    rw [inner_embed,inner_embed,net_embed c (left_data a),he]
  have hs : squareQ (a.s₁-a.s₀) x=squareQ (a.s₁-a.s₀) y := by
    apply Rat.cast_injective (α:=ℝ)
    rw [square_embed,square_embed,embed_sub]
    exact hd
  simp only [evaluate,workQ,speedQ,hw,hs]

theorem fast_same : quick l c=observe c := by
  funext t
  change evaluate c t (fastTable l c t).get=evaluate c t (pressure c t)
  by_cases h₀ : t=0
  · subst t
    rw [fastTable,if_pos rfl]
    have hh := equal_adapted (layouts a) (weights a)
      (shifted_table l (left_data a) (right_data a) c)
      (adjusted_correct (first a) (last a) (embed a.u) (layouts a))
    apply readings_equal c
    · rw [left_pressure]
      exact hh.1
    rw [left_pressure]
    exact hh.2
  by_cases h₁ : t=1
  · subst t
    rw [fastTable,if_neg one_ne_zero,if_pos rfl]
    have hs : SameLayout (last a) (first a) := ⟨rfl,rfl⟩
    have hh := equal_adapted hs (weights a).symm
      (shifted_table l (right_data a) (left_data a) c)
      (adjusted_correct (last a) (first a) (embed a.u) hs)
    apply readings_equal c
    · rw [right_pressure]
      exact hh.1
    rw [right_pressure,flip_weights,flip_weights _ _ (adjusted _ _ _)]
    exact congrArg Neg.neg hh.2
  rw [fastTable,pressure,if_neg h₀,if_neg h₁,if_neg h₀,if_neg h₁]
  rfl

theorem fast_terminates (q : ℚ) : Eventual (quick l c) q initial := by
  rw [fast_same]
  exact terminates c q

def runFast (q : ℚ) : Report := search (quick l c) q initial (fast_terminates l c q)

theorem fast_result (q : ℚ) : runFast l c q=solve c q := by
  unfold runFast
  generalize h : fast_terminates l c q = ht
  clear h
  revert ht
  rw [fast_same]
  exact fun _ => rfl

theorem fast_decides (q : ℚ) :
    ExactOrder (objective a) q (sign q (runFast l c q)) := by
  rw [fast_result]
  exact decides c q

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.flip_weights
#print axioms Kasumi.PressureExact.readings_equal
#print axioms Kasumi.PressureExact.fast_same
#print axioms Kasumi.PressureExact.fast_terminates
#print axioms Kasumi.PressureExact.fast_result
#print axioms Kasumi.PressureExact.fast_decides
