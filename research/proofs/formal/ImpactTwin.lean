import ImpactEchoRange
import ImpactInstrument

/-! Synchronization after the first interaction. Sharing a receiving
liquid and its transmitted pressure suffices for all subsequent axial
kinematics through the first return. The two gas packets can occupy
different intervals, so the common observation box encloses both. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film

structure Common (S T : Stack) : Prop where
  liquid : S.liquid = T.liquid
  solid : S.solid = T.solid
  depth : S.depth = T.depth
  water : S.water = T.water

structure Shared {S T : Stack} (u : Window S) (v : Window T) : Prop where
  start : u.start = v.start
  finish : u.finish = v.finish
  left : u.left = v.left
  right : u.right = v.right

/-- The order fixes labels, with the larger gas exponent in the second run. -/
structure Twin (o : Shot) (a b : Fluid) (S T : Stack) : Prop where
  common : Common S T
  gas : S.gas = incident o a
  other : T.gas = incident o b
  first : Fits o a
  second : Fits o b
  order : a.g.γ < b.g.γ
  mismatch : S.liquid.load.Z o.d ≠ o.Z
  signal : S.f = T.f
  rest : S.g = T.g

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}

namespace Shared

theorem box (p : Shared u v) : u.box = v.box := by
  rw [Window.box,Window.box,p.start,p.finish,p.left,p.right]

theorem inside (p : Shared u v) (z : X) : u.inside z ↔ v.inside z := by
  rw [Window.inside,Window.inside,p.start,p.finish,p.left,p.right]

end Shared

namespace Common

theorem transmitted_equal (p : Common S T) :
    S.gas.star S.liquid.load = T.gas.star T.liquid.load :=
  congrArg Incident.d p.water

theorem load (p : Common S T) : S.load = T.load := congrArg Solid.load p.solid

theorem impact (p : Common S T) : S.impact = T.impact := by
  rw [Stack.impact,Stack.impact,p.water,p.load]

theorem speed (p : Common S T) : S.speed = T.speed := by
  rw [Stack.speed,Stack.speed,p.water,p.load]

theorem delta (p : Common S T) : S.water.delta S.load = T.water.delta T.load := by
  rw [p.water,p.load]

theorem time (p : Common S T) : S.arrive = T.arrive := by
  rw [Stack.arrive,Stack.arrive,p.depth,p.water]

theorem back (p : Common S T) : S.back = T.back := by
  rw [Stack.back,Stack.back,p.time,p.depth,p.water,p.load]

theorem oriented (p : Common S T) : S.Oriented ↔ T.Oriented := by
  rw [Stack.Oriented,Stack.Oriented,p.speed,p.solid]

theorem safe (p : Common S T) (t : ℝ) : S.Safe t ↔ T.Safe t := by
  rw [Stack.Safe,Stack.Safe,p.back,p.delta]

end Common

namespace Twin

theorem crossing (p : Twin o a b S T) :
    (incident o a).star S.liquid.load = (incident o b).star S.liquid.load := by
  rw [←p.gas,←p.other,p.common.transmitted_equal,p.common.liquid]

theorem small (p : Twin o a b S T) : S.water.d < o.d / 4 := by
  have h := p.crossing
  rw [Stack.water,p.gas]
  exact lt_of_not_ge fun hi =>
    p.order.ne (congrArg (fun x : Fluid => x.g.γ)
      (decisive_pressure p.first p.second _ p.mismatch hi h))

theorem released (p : Twin o a b S T) :
    S.gas.delta S.liquid.load < 0 ∧ T.gas.delta T.liquid.load < 0 := by
  have hs : S.water.d < o.d := p.small.trans (by linarith [o.rise])
  have ht : T.water.d < o.d := by rw [←p.common.water]; exact hs
  exact ⟨sub_neg.mpr (hs.trans_eq (congrArg Incident.d p.gas).symm),
    sub_neg.mpr (ht.trans_eq (congrArg Incident.d p.other).symm)⟩

theorem pressures (p : Twin o a b S T) (L : Load) :
    read o a S.liquid L = read o b T.liquid L := by
  rw [←p.common.liquid]
  exact (read_iff _ _ _ _ _).mpr p.crossing

theorem density (p : Twin o a b S T) :
    (T.gas.out T.liquid.load).ρ < (S.gas.out S.liquid.load).ρ := by
  rw [p.gas,p.other,←p.common.liquid]
  exact density_strict p.first p.second p.order _ p.mismatch p.crossing

theorem heads (p : Twin o a b S T) :
    T.gas.rear T.liquid.load < S.gas.rear S.liquid.load := by
  rw [T.gas.rear_fan _ p.released.2,S.gas.rear_fan _ p.released.1,p.gas,p.other,
    Fan.head,Fan.head,show (incident o a).v = o.piston from p.first.v,
    show (incident o b).v = o.piston from p.second.v,post_speed p.first,post_speed p.second]
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ (scale_pos o)
  exact Real.sqrt_lt_sqrt (add_nonneg zero_le_one
    (mul_pos (zero_lt_one.trans a.g.exponent) (positive o)).le)
      (add_lt_add_left (mul_lt_mul_of_pos_right p.order (positive o)) _)

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.Shared.box
#print axioms Kasumi.Impact.Echo.Shared.inside
#print axioms Kasumi.Impact.Echo.Common.transmitted_equal
#print axioms Kasumi.Impact.Echo.Common.load
#print axioms Kasumi.Impact.Echo.Common.impact
#print axioms Kasumi.Impact.Echo.Common.speed
#print axioms Kasumi.Impact.Echo.Common.delta
#print axioms Kasumi.Impact.Echo.Common.time
#print axioms Kasumi.Impact.Echo.Common.back
#print axioms Kasumi.Impact.Echo.Common.oriented
#print axioms Kasumi.Impact.Echo.Common.safe
#print axioms Kasumi.Impact.Echo.Twin.crossing
#print axioms Kasumi.Impact.Echo.Twin.small
#print axioms Kasumi.Impact.Echo.Twin.released
#print axioms Kasumi.Impact.Echo.Twin.pressures
#print axioms Kasumi.Impact.Echo.Twin.density
#print axioms Kasumi.Impact.Echo.Twin.heads
