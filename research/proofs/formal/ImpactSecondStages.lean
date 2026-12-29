import ImpactSecondFront
import ImpactSecondSolid

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Material boundaries move with the normal velocity on both sides.
The only longitudinal entropy production in the liquid and plate
comes from the two liquid shocks. The reflected term is zero at match. -/

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {φ : Scalar}

def pool : Tile :=
  liquid d S.liquid 0 b i w.start 0 (still 0) (still S.depth)

def transit (S : Stack) : Tile :=
  let m := path 0 0 S.water.s
  beside m
    (liquid d S.water.post S.water.v b i 0 S.arrive (path 0 0 S.water.v) m)
    (liquid d S.liquid 0 b i 0 S.arrive m (still S.depth))

def rebound : Tile :=
  let l := path 0 0 S.water.v
  let m := reverseLine S
  if S.water.delta S.load = 0 then
    liquid d S.water.post S.water.v b i S.arrive w.finish l (aligned S)
  else
    beside m
      (liquid d S.water.post S.water.v b i S.arrive w.finish l m)
      (liquid d (S.water.out S.load) S.speed b i S.arrive w.finish m (aligned S))

def plateWall (a e : ℝ) (φ : Scalar) :=
  faceAt a e φ (still w.right) (plateFlux d S.solid 0 b)

def backing (a e : ℝ) : Tile :=
  solid d S.solid 0 b a e (still S.depth) (still w.right)

def driven : Tile :=
  let m := path S.depth S.arrive S.solid.c
  beside m
    (solid d S.solid S.speed b S.arrive w.finish (aligned S) m)
    (solid d S.solid 0 b S.arrive w.finish m (still w.right))

def advanceShock (S : Stack) (φ : Scalar) :=
  span 0 S.arrive (path 0 0 S.water.s) (scaled b φ) * S.liquid.production S.water.d

def returnShock (φ : Scalar) :=
  span S.arrive w.finish (path S.depth S.arrive (S.water.tip S.load)) (scaled b φ) *
    S.water.reflectEntropy S.load

theorem pool_law (hp : ContDiff ℝ 1 φ) :
    Law φ b w.start 0 (still 0) (still S.depth) (pool d w b i) 0 0 0 := by
  have ho : Ordered w.start 0 (still 0) (still S.depth) :=
    fun _ _ => by rw [still_pos,still_pos]; exact S.deep.le
  have t := liquid_law d S.liquid 0 b i w.early ho hp
  rw [liquid_wall d S.liquid 0 b i _ _ (m := still 0) rfl,
    liquid_wall d S.liquid 0 b i _ _ (m := still S.depth) rfl] at t
  exact t

theorem transit_law (S : Stack) (hp : ContDiff ℝ 1 φ) :
    Law φ b 0 S.arrive (path 0 0 S.water.v) (still S.depth) (transit d b i S) 0 0
      (advanceShock b S φ) := by
  obtain ⟨hl,hr⟩ := Window.front (S := S)
  have u := liquid_law d S.water.post S.water.v b i S.time_pos hl hp
  have v := liquid_law d S.liquid 0 b i S.time_pos hr hp
  rw [liquid_wall d S.water.post S.water.v b i _ _ (m := path 0 0 S.water.v) rfl] at u
  rw [liquid_wall d S.liquid 0 b i _ _ (m := still S.depth) rfl] at v
  have j := liquid_forward d S.liquid b i 0 S.arrive (path 0 0 S.water.s) S.water.strong rfl hp
  simpa only [zero_add] using spatial u v j

theorem rebound_law (hn : Nonexpanding S) (hp : ContDiff ℝ 1 φ) :
    Law φ b S.arrive w.finish (path 0 0 S.water.v) (aligned S) (rebound d w b i) 0 0
      (returnShock w b φ) := by
  rw [rebound,returnShock]
  by_cases h : S.water.delta S.load = 0
  · rw [if_pos h,(S.water.entropy_release _ h.le).2,mul_zero]
    have t := liquid_law d S.water.post S.water.v b i w.late (w.quiet h) hp
    rw [liquid_wall d S.water.post S.water.v b i _ _ (m := path 0 0 S.water.v) rfl,
      liquid_wall d S.water.post S.water.v b i _ _ (m := path S.depth S.arrive S.speed)
        (S.speed_match h)] at t
    exact t
  rw [if_neg h]
  have k := S.water.rear_order S.load
  have hr : Ordered S.arrive w.finish (reverseLine S) (aligned S) :=
    paths_ordered (k.1.trans k.2.le) le_rfl
  have u := liquid_law d S.water.post S.water.v b i w.late (w.before_return h) hp
  have v := liquid_law d (S.water.out S.load) S.speed b i w.late hr hp
  rw [liquid_wall d S.water.post S.water.v b i _ _ (m := path 0 0 S.water.v) rfl] at u
  rw [liquid_wall d _ S.speed b i _ _ (m := aligned S) rfl] at v
  have j := reverse_jump d b i S.arrive w.finish S (lt_of_le_of_ne hn (Ne.symm h)) hp
  simpa only [zero_add] using spatial u v j

theorem backing_law {a e : ℝ} (ha : a < e) (ht : d.start ≤ a) (hp : ContDiff ℝ 1 φ) :
    Law φ b a e (still S.depth) (still w.right) (backing d w b a e) 0 (plateWall d w b a e φ) 0 := by
  have ho : Ordered a e (still S.depth) (still w.right) :=
    fun _ _ => by rw [still_pos,still_pos]; exact w.right_gt.le
  have t := solid_law d S.solid b ha ho S.solid.speed ht hp
  rw [solid_wall d _ 0 b _ _ (m := still S.depth) rfl] at t
  exact t

theorem driven_law (h : S.Oriented) (ht : d.start ≤ S.arrive) (hp : ContDiff ℝ 1 φ) :
    Law φ b S.arrive w.finish (aligned S) (still w.right) (driven d w b) 0
      (plateWall d w b S.arrive w.finish φ) 0 := by
  have hl : Ordered S.arrive w.finish (aligned S) (path S.depth S.arrive S.solid.c) :=
    paths_ordered h.le le_rfl
  have u := solid_law d S.solid b w.late hl h ht hp
  have v := solid_law d S.solid b w.late w.wave S.solid.speed ht hp
  rw [solid_wall d _ S.speed b _ _ (m := aligned S) rfl] at u
  have j := solid_wave d S.solid b h S.arrive w.finish (m := path S.depth S.arrive S.solid.c) rfl φ
  simpa only [zero_add] using spatial u v j

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.pool_law
#print axioms Kasumi.Impact.Film.Second.transit_law
#print axioms Kasumi.Impact.Film.Second.rebound_law
#print axioms Kasumi.Impact.Film.Second.backing_law
#print axioms Kasumi.Impact.Film.Second.driven_law
