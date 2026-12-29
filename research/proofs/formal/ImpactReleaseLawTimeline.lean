import ImpactReleaseLawFan
import ImpactReleaseGeometry
import ImpactSecondTimeline

/-! Use the same spatial subdivision as the released mechanical film.
All three time intervals use the same two test functions. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge
open Kasumi.Impact.Film.Second (Tile Law beside across liquid reflected driven middle
  faceAt liquid_law liquid_wall reflected_law driven_law spatial temporal gasWall plateWall
  gasShock returnShock early_law middle_law initial_match leftFlux rightFlux fronts front_sum)

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {φ : Scalar}

def expansion : Tile :=
  fanTile d S.water.post S.water.v S.depth S.arrive b i w.finish (reverseLine S) (forward S)

def beforeFan : Tile :=
  beside (path 0 0 S.water.v) (reflected w b S.arrive w.finish)
    (liquid d S.water.post S.water.v b i S.arrive w.finish (path 0 0 S.water.v) (reverseLine S))

def beyondFan : Tile :=
  beside (aligned S)
    (liquid d (S.water.out S.load) S.speed b i S.arrive w.finish (forward S) (aligned S))
    (driven d w b)

def late : Tile :=
  beside (forward S) (beside (reverseLine S) (beforeFan d w b i) (expansion d w b i))
    (beyondFan d w b i)

def run : Tile :=
  across S.arrive (across 0 (Film.Second.early d w b i) (middle d w b i)) (late d w b i)

def fanCurrent (S : Stack) :=
  entropyFlux d S.water.post S.water.v S.depth S.arrive b i

theorem before_law (hn : Expanding S) (hp : ContDiff ℝ 1 φ) :
    Law φ b S.arrive w.finish (still w.left) (reverseLine S) (beforeFan d w b i)
      (gasWall w S.arrive w.finish φ)
      (faceAt S.arrive w.finish φ (reverseLine S) (wetEntropyFlux d S.water.post S.water.v b i))
      (gasShock S S.arrive w.finish φ) := by
  have h := liquid_law d S.water.post S.water.v b i w.late (w.before_return (ne_of_lt hn)) hp
  rw [liquid_wall d _ S.water.v b i _ _ (m := path 0 0 S.water.v) rfl] at h
  simpa only [add_zero] using spatial (reflected_law w b S.time_pos.le le_rfl w.late hp)
    h (sub_self _)

theorem beyond_law (ho : S.Oriented) (ht : d.start ≤ S.arrive) (hp : ContDiff ℝ 1 φ) :
    Law φ b S.arrive w.finish (forward S) (still w.right) (beyondFan d w b i)
      (faceAt S.arrive w.finish φ (forward S) (wetEntropyFlux d (S.water.out S.load) S.speed b i))
      (plateWall d w b S.arrive w.finish φ) 0 := by
  have h := liquid_law d (S.water.out S.load) S.speed b i w.late
    (l := forward S) (r := aligned S) (paths_ordered (S.water.rear_order S.load).2.le le_rfl) hp
  rw [liquid_wall d _ S.speed b i _ _ (m := aligned S) rfl] at h
  simpa only [add_zero] using spatial h (driven_law d w b ho ht hp) (sub_self _)

theorem expansion_law (hn : Expanding S) (hp : ContDiff ℝ 1 φ) :
    Law φ b S.arrive w.finish (reverseLine S) (forward S) (expansion d w b i)
      (faceAt S.arrive w.finish φ (reverseLine S) (fanCurrent d b i S))
      (faceAt S.arrive w.finish φ (forward S) (fanCurrent d b i S)) 0 := by
  rw [expansion,(positions hn).1,(positions hn).2]
  exact fan_law d _ _ _ _ b i (S.water.range _) hn w.late hp

theorem late_law (ho : S.Oriented) (hn : Expanding S) (ht : d.start ≤ S.arrive)
    (hp : ContDiff ℝ 1 φ) :
    Law φ b S.arrive w.finish (still w.left) (still w.right) (late d w b i)
      (gasWall w S.arrive w.finish φ) (plateWall d w b S.arrive w.finish φ)
      (gasShock S S.arrive w.finish φ + returnShock w b φ) := by
  have h : faceAt S.arrive w.finish φ (reverseLine S) (fanCurrent d b i S) -
      faceAt S.arrive w.finish φ (reverseLine S) (wetEntropyFlux d S.water.post S.water.v b i) = 0 := by
    rw [(positions hn).1]
    exact head_continuity d _ _ _ _ b i _ _
  have k : faceAt S.arrive w.finish φ (forward S) (wetEntropyFlux d (S.water.out S.load) S.speed b i) -
      faceAt S.arrive w.finish φ (forward S) (fanCurrent d b i S) = 0 := by
    rw [(positions hn).2,Stack.speed,S.water.speed_fan S.load (le_of_lt hn),
      Incident.out,dif_pos (show S.water.delta S.load < 0 from hn)]
    exact tail_continuity d _ _ _ _ b i _ _ (S.water.range _)
  have p := spatial (before_law d w b i hn hp) (expansion_law d w b i hn hp) h
  rw [returnShock,(S.water.entropy_release S.load (le_of_lt hn)).2,mul_zero,add_zero]
  simpa only [add_zero] using spatial p (beyond_law d w b i ho ht hp) k

theorem final_match (φ : Scalar) :
    (middle d w b i).last φ = (late d w b i).first φ := by
  simp only [middle,late,beforeFan,beyondFan,expansion,fanTile,beside,Pi.add_apply,
    Film.Second.gas_reflection_join,Film.Second.transit,Film.Second.backing,driven,
    Film.Second.solid,liquid,Film.Second.cell,aligned,reverseLine,forward,still_pos,path_start,
    path_pos,sub_zero,zero_add,S.timing,sub_self,mul_zero,add_zero,slice_zero]

theorem run_law (ho : S.Oriented) (hn : Expanding S) (ht : d.start ≤ w.start)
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

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.before_law
#print axioms Kasumi.Impact.Film.Release.Second.beyond_law
#print axioms Kasumi.Impact.Film.Release.Second.expansion_law
#print axioms Kasumi.Impact.Film.Release.Second.late_law
#print axioms Kasumi.Impact.Film.Release.Second.final_match
#print axioms Kasumi.Impact.Film.Release.Second.run_law
