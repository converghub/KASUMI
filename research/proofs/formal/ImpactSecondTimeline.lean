import ImpactSecondFan
import ImpactSecondStages

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Complete physical box. Identical time traces are established at the
two interactions before coupling the neighbouring time intervals. -/

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def early : Tile :=
  beside (still 0) (incoming w b)
    (beside (still S.depth) (pool d w b i) (backing d w b w.start 0))

def middle : Tile :=
  beside (still S.depth)
    (beside (path 0 0 S.water.v) (reflected w b 0 S.arrive) (transit d b i S))
    (backing d w b 0 S.arrive)

def late : Tile :=
  beside (aligned S)
    (beside (path 0 0 S.water.v) (reflected w b S.arrive w.finish) (rebound d w b i))
    (driven d w b)

def run : Tile :=
  across S.arrive (across 0 (early d w b i) (middle d w b i)) (late d w b i)

def leftFlux (φ : Scalar) :=
  gasWall w w.start 0 φ + gasWall w 0 S.arrive φ + gasWall w S.arrive w.finish φ

def rightFlux (φ : Scalar) :=
  plateWall d w b w.start 0 φ + plateWall d w b 0 S.arrive φ +
    plateWall d w b S.arrive w.finish φ

def fronts (φ : Scalar) := w.gasProduction φ + w.liquidProduction (scaled b φ)

theorem initial_match (φ : Scalar) :
    (early d w b i).last φ = (middle d w b i).first φ := by
  simp only [early,middle,beside,Pi.add_apply,gas_collision,pool,transit,backing,solid,
    liquid,cell,still_pos,path_start,slice_zero,zero_add,add_assoc]

theorem final_match (φ : Scalar) :
    (middle d w b i).last φ = (late d w b i).first φ := by
  unfold middle late rebound
  split <;> simp only [beside,Pi.add_apply,gas_reflection_join,transit,backing,driven,solid,
    liquid,cell,aligned,reverseLine,still_pos,path_start,path_pos,sub_zero,zero_add,
    S.timing,sub_self,mul_zero,add_zero,slice_zero]

variable {φ : Scalar}

theorem early_law (ht : d.start ≤ w.start) (hp : ContDiff ℝ 1 φ) :
    Law φ b w.start 0 (still w.left) (still w.right) (early d w b i)
      (gasWall w w.start 0 φ) (plateWall d w b w.start 0 φ)
      (span w.start 0 (path 0 0 S.gas.s) φ * S.gas.a.production S.gas.d) := by
  have t := spatial (pool_law d w b i hp) (backing_law d w b w.early ht hp) (sub_self _)
  simpa only [add_zero] using spatial (incoming_law w b hp) t (sub_self _)

theorem middle_law (ht : d.start ≤ 0) (hp : ContDiff ℝ 1 φ) :
    Law φ b 0 S.arrive (still w.left) (still w.right) (middle d w b i)
      (gasWall w 0 S.arrive φ) (plateWall d w b 0 S.arrive φ)
      (gasShock S 0 S.arrive φ + advanceShock b S φ) := by
  have t := spatial (reflected_law w b le_rfl w.late.le S.time_pos hp)
    (transit_law d b i S hp) (sub_self _)
  simpa only [add_zero] using spatial t (backing_law d w b S.time_pos ht hp) (sub_self _)

theorem late_law (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ S.arrive)
    (hp : ContDiff ℝ 1 φ) :
    Law φ b S.arrive w.finish (still w.left) (still w.right) (late d w b i)
      (gasWall w S.arrive w.finish φ) (plateWall d w b S.arrive w.finish φ)
      (gasShock S S.arrive w.finish φ + returnShock w b φ) := by
  have t := spatial (reflected_law w b S.time_pos.le le_rfl w.late hp)
    (rebound_law d w b i hn hp) (sub_self _)
  simpa only [add_zero] using spatial t (driven_law d w b ho ht hp) (sub_self _)

theorem front_sum (hp : Continuous φ) :
    span w.start 0 (path 0 0 S.gas.s) φ * S.gas.a.production S.gas.d +
      (gasShock S 0 S.arrive φ + advanceShock b S φ) +
      (gasShock S S.arrive w.finish φ + returnShock w b φ) = fronts w b φ := by
  rw [fronts,Window.gasProduction,Window.liquidProduction,span_add S.time_pos.le w.late.le _ hp]
  unfold gasShock advanceShock returnShock
  ring

theorem run_law (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
    (hp : ContDiff ℝ 1 φ) :
    Law φ b w.start w.finish (still w.left) (still w.right) (run d w b i)
      (leftFlux w φ) (rightFlux d w b φ) (fronts w b φ) := by
  have h := ht.trans w.early.le
  have first := temporal (early_law d w b i ht hp) (middle_law d w b i h hp)
    w.early.le S.time_pos.le (initial_match d w b i φ)
  have last := late_law d w b i ho hn (h.trans S.time_pos.le) hp
  have total := temporal first last (w.early.le.trans S.time_pos.le) w.late.le
    (final_match d w b i φ)
  rw [front_sum w b hp.continuous] at total
  exact total

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.initial_match
#print axioms Kasumi.Impact.Film.Second.final_match
#print axioms Kasumi.Impact.Film.Second.early_law
#print axioms Kasumi.Impact.Film.Second.middle_law
#print axioms Kasumi.Impact.Film.Second.late_law
#print axioms Kasumi.Impact.Film.Second.front_sum
#print axioms Kasumi.Impact.Film.Second.run_law
