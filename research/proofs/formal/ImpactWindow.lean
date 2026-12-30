import ImpactTrack

/-! A fixed observation box. Both ends can be chosen before the
experiment. The terminal time can reach the first reflected return,
or be arbitrary if the second interface produces no reflected wave. -/
noncomputable section
namespace Kasumi.Impact
open Wedge

def still (x : ℝ) : Line := ⟨x,0⟩

theorem still_pos (x u : ℝ) : pos (still x) u = x := by simp [pos,still]

theorem path_start (x t s : ℝ) : pos (path x t s) t = x := by simp [path_pos]

theorem paths_ordered {a b x t s v : ℝ} (h : s ≤ v) (ht : t ≤ a) :
    Ordered a b (path x t s) (path x t v) := by
  intro y hy
  rw [path_pos,path_pos]
  exact add_le_add_left (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (ht.trans hy.1))) _

structure Window (S : Stack) where
  start : ℝ
  finish : ℝ
  left : ℝ
  right : ℝ
  early : start < 0
  late : S.arrive < finish
  safe : S.Safe finish
  initial : left ≤ S.gas.s * start
  reflection : S.gas.delta S.liquid.load ≠ 0 →
    left ≤ S.gas.rear S.liquid.load * finish
  final : S.depth + S.solid.c * (finish - S.arrive) ≤ right

variable {S : Stack}

def enclosure (S : Stack) {a b : ℝ} (ha : a < 0) (hb : S.arrive < b) (hs : S.Safe b)
    (h : ℝ) (hh : 0 ≤ h) : Window S where
  start := a
  finish := b
  left := min (S.gas.s*a) (S.gas.rear S.liquid.load*b) - h
  right := S.depth + S.solid.c*(b-S.arrive) + h
  early := ha
  late := hb
  safe := hs
  initial := (sub_le_self _ hh).trans (min_le_left _ _)
  reflection := fun _ => (sub_le_self _ hh).trans (min_le_right _ _)
  final := le_add_of_nonneg_right hh

variable (w : Window S)

namespace Window

theorem left_neg : w.left < 0 :=
  w.initial.trans_lt (mul_neg_of_pos_of_neg S.gas.speed_pos w.early)

theorem right_gt : S.depth < w.right :=
  (lt_add_of_pos_right _ (mul_pos S.solid.speed (sub_pos.mpr w.late))).trans_le w.final

theorem incoming :
    Ordered w.start 0 (still w.left) (path 0 0 S.gas.s) ∧
    Ordered w.start 0 (path 0 0 S.gas.s) (still 0) := by
  constructor
  · intro y hy
    rw [still_pos,path_pos,zero_add,sub_zero]
    exact w.initial.trans (mul_le_mul_of_nonneg_left hy.1 S.gas.speed_pos.le)
  intro y hy
  rw [still_pos,path_pos,zero_add,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos S.gas.speed_pos.le hy.2

theorem reflected (h : S.gas.delta S.liquid.load ≠ 0) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ w.finish) :
    Ordered a b (still w.left) (path 0 0 (S.gas.rear S.liquid.load)) := by
  intro y hy
  rw [still_pos,path_pos,zero_add,sub_zero]
  rcases le_total 0 (S.gas.rear S.liquid.load) with hv|hv
  · exact w.left_neg.le.trans (mul_nonneg hv (ha.trans hy.1))
  exact (w.reflection h).trans (mul_le_mul_of_nonpos_left (hy.2.trans hb) hv)

theorem front :
    Ordered 0 S.arrive (path 0 0 S.water.v) (path 0 0 S.water.s) ∧
    Ordered 0 S.arrive (path 0 0 S.water.s) (still S.depth) := by
  refine ⟨paths_ordered S.water.faster.le le_rfl,fun y hy => ?_⟩
  rw [path_pos,still_pos,zero_add,sub_zero]
  exact (mul_le_mul_of_nonneg_left hy.2 S.water.speed_pos.le).trans_eq S.timing

theorem before_return (h : S.water.delta S.load ≠ 0) :
    Ordered S.arrive w.finish (path 0 0 S.water.v)
      (path S.depth S.arrive (S.water.rear S.load)) := by
  intro y hy
  rw [path_pos,path_pos,zero_add,sub_zero]
  exact (S.until_iff y).mpr (hy.2.trans (w.safe.resolve_right h))

theorem quiet (h : S.water.delta S.load = 0) :
    Ordered S.arrive w.finish (path 0 0 S.water.v) (path S.depth S.arrive S.speed) := by
  intro y _
  rw [path_pos,path_pos,zero_add,sub_zero,S.speed_match h]
  linarith only [S.compressed]

theorem wave :
    Ordered S.arrive w.finish (path S.depth S.arrive S.solid.c) (still w.right) := by
  intro y hy
  rw [path_pos,still_pos]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 S.arrive)
    S.solid.speed.le) _).trans w.final

end Window

end Kasumi.Impact
#print axioms Kasumi.Impact.still_pos
#print axioms Kasumi.Impact.path_start
#print axioms Kasumi.Impact.paths_ordered
#print axioms Kasumi.Impact.Window.left_neg
#print axioms Kasumi.Impact.Window.right_gt
#print axioms Kasumi.Impact.Window.incoming
#print axioms Kasumi.Impact.Window.reflected
#print axioms Kasumi.Impact.Window.front
#print axioms Kasumi.Impact.Window.before_return
#print axioms Kasumi.Impact.Window.quiet
#print axioms Kasumi.Impact.Window.wave
