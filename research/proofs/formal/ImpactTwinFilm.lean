import ImpactTwinSupport
import ImpactTwinEntropy
import ImpactTwinDynamics

/-! An observation theorem on actual physical windows. The nonshock
functionals coincide even without smoothness of the two test weights.
Smooth joined tests vanishing at the exterior additionally obey the
weak balances recorded by Laws. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film MeasureTheory

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}

theorem fan_observed (p : Common S T) (w : Shared u v) (d : Setup) (h : S.Oriented)
    (hn : S.water.delta S.load < 0) :
    Release.fanRegion u = Release.fanRegion v ∧ Release.fanRegion u ⊆ u.box ∧
    0 < volume (Release.fanRegion u) ∧
    ∀ᵐ z ∂volume.restrict (Release.fanRegion u), ∀ j,
      Solution.pair d u j z = Release.fanPair d j S ∧
      Solution.pair d v j z = Release.fanPair d j S := by
  have ht : T.water.delta T.load < 0 := by rw [←p.delta]; exact hn
  have he := Release.fan_selected d v ht
  rw [←p.fan_eq w] at he
  refine ⟨p.fan_eq w,Release.fan_subset d u h hn,Release.fan_volume u hn,?_⟩
  filter_upwards [Release.fan_selected d u hn,he] with z hz hy
  intro j
  rw [Solution.pair,Solution.pair,if_pos hn,if_pos ht,hz.2.2,hy.2.2]
  simp only [Release.fanPair,p.water,p.depth,p.time,and_self]

theorem fan_difference (p : Twin o a b S T) (w : Shared u v) (d : Setup) (h : S.Oriented)
    {start finish : ℝ} (hp : 0 ≤ start) (hf : start < finish) (he : finish ≤ u.finish) :
    0 < volume (u.box ∩ {z | start < z 0 ∧ z 0 < finish ∧ ∀ j i,
      let B := sample (record d u) j i z
      let C := sample (record d v) j i z
      B.p z ≠ C.p z ∨ B.v z 0 ≠ C.v z 0}) := by
  rw [w.box]
  have hr : T.gas.tip T.liquid.load ≤ T.water.v := by
    rw [←p.common.water]
    exact p.nested.2.2.2.le
  apply strip_volume v (p.common.oriented.mp h) p.released.2 hp hf (he.trans_eq w.finish)
    le_rfl (fan_wide _ _ p.released.2) hr
  intro z hz hz' hl hx j i
  exact p.fan_distinction w d j i (hp.trans_lt hz) (hz'.le.trans he) hl hx

structure Observations (d : Setup) {S T : Stack} (u : Window S) (v : Window T) : Prop where
  box : u.box = v.box
  probe : Film.probe u = Film.probe v
  tests : ∀ φ, OuterZero u φ ↔ OuterZero v φ
  impact : S.impact = T.impact
  speed : S.speed = T.speed
  arrive : S.arrive = T.arrive
  back : S.back = T.back
  motion : Solution.motion d S = Solution.motion d T
  materials : S.material = T.material
  before : (record d u).before = (record d v).before
  pair : ∀ j z, downstream S z → Solution.pair d u j z = Solution.pair d v j z
  field : ∀ j i z, downstream S z → Solution.field d u j i z = Solution.field d v j i z
  current : ∀ j i z, downstream S z → ∀ c : Channel,
    c.flow (Solution.field d u j i z) = c.flow (Solution.field d v j i z)
  support : ∀ j i z, z ∈ u.box →
    (sample (record d u) j i z ≠ sample (record d v) j i z ↔ changed S T z)
  sensor : ∀ j i z, z ∈ u.box →
    (materialRead (record d u) j i z ≠ materialRead (record d v) j i z ↔ changed S T z)
  separated : record d u ≠ record d v

structure Measurements (d : Setup) (o : Shot) (a b : Fluid)
    {S T : Stack} (u : Window S) (v : Window T) : Prop where
  heat : ∀ φ i, i ≠ 0 → Solution.heating d u φ i = Solution.heating d v φ i
  shock : ∀ φ, Solution.heating d v φ 0 - Solution.heating d u φ 0 =
    incidentWeight o u.start φ * (b.heat o.d - a.heat o.d)
  entropy : ∀ φ i, i ≠ 0 → Solution.production d u φ i = Solution.production d v φ i
  front : ∀ φ, Solution.production d v φ 0 - Solution.production d u φ 0 =
    incidentWeight o u.start φ * (b.production o.d - a.production o.d)
  probe : Solution.heating d u (Film.probe u) 0 < Solution.heating d v (Film.probe v) 0
  four : let m := Solution.ledger d u
         let n := Solution.ledger d v
         m.drag = n.drag ∧ m.fluid = n.fluid ∧ m.solid = n.solid ∧ m.slip = n.slip
  gap : (Solution.ledger d v).front - (Solution.ledger d u).front =
    4 * (-u.start) * (b.heat o.d - a.heat o.d)
  order : (Solution.ledger d u).front < (Solution.ledger d v).front

structure PairedFilm (d : Setup) (o : Shot) (a b : Fluid)
    {S T : Stack} (u : Window S) (v : Window T) : Prop where
  twin : Twin o a b S T
  shared : Shared u v
  first : Laws d u
  second : Laws d v
  observed : Observations d u v
  measured : Measurements d o a b u v

namespace Twin

variable (p : Twin o a b S T)
include p

theorem observations (w : Shared u v) (d : Setup) : Observations d u v := by
  have c := p.common
  exact ⟨w.box,w.probe_eq,w.test,c.impact,c.speed,c.time,c.back,c.motion d,c.materials,
    p.early w d,fun j _ => c.pair_eq d j w,fun j i _ => c.field_eq d j i w,
    fun j i _ hz k => congrArg k.flow (c.field_eq d j i w hz),
    fun j i _ hz => p.exact_support w d j i hz.1.2,
    fun j i _ hz => p.distinguishes w d j i hz.1.2,p.different w d⟩

theorem measurements (w : Shared u v) (d : Setup) (h : S.Oriented) :
    Measurements d o a b u v := by
  have c := p.common
  exact ⟨c.nonshock w d,c.heat_gap w p.first p.second p.gas p.other d,
    c.entropy_nonshock w d,c.entropy_gap w p.first p.second p.gas p.other d,
    c.probe_gap w p.first p.second p.gas p.other p.order d,c.four_totals w d h,
    c.totals_gap w p.first p.second p.gas p.other d h,
    c.strict w p.first p.second p.gas p.other d h p.order⟩

theorem film (w : Shared u v) (d : Setup) (h : S.Oriented) (ht : d.start ≤ u.start) :
    PairedFilm d o a b u v :=
  ⟨p,w,laws d u h ht,laws d v (p.common.oriented.mp h) (ht.trans_eq w.start),
    p.observations w d,p.measurements w d h⟩

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.fan_observed
#print axioms Kasumi.Impact.Echo.fan_difference
#print axioms Kasumi.Impact.Echo.Twin.observations
#print axioms Kasumi.Impact.Echo.Twin.measurements
#print axioms Kasumi.Impact.Echo.Twin.film
