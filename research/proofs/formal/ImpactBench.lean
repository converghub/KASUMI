import ImpactAttainment

/-! Entire matched experiments. No restriction on the second impedance
beyond positive solid stretch. Only the gas parameters are varied. -/
noncomputable section
namespace Kasumi.Impact
open Coupled

structure Bench (o : Shot) where
  liquid : Fluid
  solid : Solid.Material
  depth : ℝ
  deep : 0 < depth
  fluid_base : liquid.p = o.p
  solid_base : liquid.p = solid.p
  tune : liquid.Z o.d = o.Z
  f : ℝ → ℝ
  g : ℝ → ℝ
  smooth_f : ContDiff ℝ 2 f
  smooth_g : ContDiff ℝ 2 g

variable {o : Shot} {a : Fluid}

namespace Bench

def incoming (B : Bench o) : Incident := ⟨B.liquid,o.d,o.rise⟩
def load (B : Bench o) := Solid.load B.solid
def front (B : Bench o) := B.incoming.velocity B.load
def arrival (B : Bench o) := B.depth / B.incoming.s
def returnTime (B : Bench o) := B.arrival + (B.depth-B.incoming.v * B.arrival) /
    (B.incoming.v - B.incoming.rear B.load)
def data (B : Bench o) (h : Fits o a) : Stack where
  gas := ⟨a,o.d,o.rise⟩
  liquid := B.liquid
  solid := B.solid
  depth := B.depth
  deep := B.deep
  fluid_base := h.pressure.trans B.fluid_base.symm
  solid_base := B.solid_base
  f := B.f
  g := B.g
  smooth_f := B.smooth_f
  smooth_g := B.smooth_g

theorem matched (B : Bench o) (h : Fits o a) :
    (B.data h).gas.star B.liquid.load = o.d := by
  apply ((B.data h).gas.matched B.liquid.load).mpr
  change B.liquid.load.Z o.d = a.Z o.d
  rw [Fluid.load_Z,B.tune,h.Z]

theorem quiet (B : Bench o) (h : Fits o a) :
    (B.data h).gas.delta (B.data h).liquid.load = 0 :=
  sub_eq_zero.mpr (B.matched h)

end Bench

theorem incident_eq {x y : Incident} (ha : x.a = y.a) (hd : x.d = y.d) : x = y := by
  cases x; cases y
  dsimp at *
  congr

namespace Bench

theorem transmission (B : Bench o) (h : Fits o a) :
    (B.data h).water = B.incoming := incident_eq rfl (B.matched h)

theorem speed (B : Bench o) (h : Fits o a) :
    (B.data h).speed = B.front := by rw [Stack.speed,B.transmission]; rfl

theorem time (B : Bench o) (h : Fits o a) :
    (B.data h).arrive = B.arrival := by rw [Stack.arrive,B.transmission]; rfl

theorem back (B : Bench o) (h : Fits o a) :
    (B.data h).back = B.returnTime := by rw [Stack.back,B.transmission,B.time]; rfl

theorem match_speed (B : Bench o) : B.incoming.v = o.piston := by
  change o.d / B.liquid.Z o.d = _
  rw [B.tune,Shot.piston]

theorem positive (B : Bench o) : 0 < B.arrival :=
  div_pos B.deep B.incoming.speed_pos

end Bench

structure Study (B : Bench o) where
  start : ℝ
  finish : ℝ
  left : ℝ
  right : ℝ
  early : start < 0
  late : B.arrival < finish
  safe : finish ≤ B.returnTime ∨ B.incoming.delta B.load = 0
  initial : left ≤ o.speed * start
  final : B.depth + B.solid.c * (finish - B.arrival) ≤ right
  oriented : B.front < B.solid.c

variable {B : Bench o} (E : Study B)

namespace Study

def run (h : Fits o a) : Window (B.data h) where
  start := E.start
  finish := E.finish
  left := E.left
  right := E.right
  early := E.early
  late := by rw [B.time]; exact E.late
  safe := by rw [Stack.Safe,B.back,B.transmission]; exact E.safe
  initial := by change E.left ≤ a.s o.d * E.start; rw [h.s]; exact E.initial
  reflection := fun bad => (bad (B.quiet h)).elim
  final := by rw [B.time]; exact E.final

theorem valid (h : Fits o a) (s : Study B) : (B.data h).Oriented := by
  rw [Stack.Oriented,B.speed]
  exact s.oriented

def tail := B.arrival * B.liquid.heat o.d +
    (E.finish-B.arrival) * B.incoming.reflectHeat B.load

theorem events (h : Fits o a) :
    (E.run h).events = (-E.start) * a.heat o.d + E.tail := by
  rw [Window.events,((B.data h).gas.no_source _ (B.quiet h).le).2,
    mul_zero,add_zero,B.time,B.transmission,tail,add_assoc]
  rfl

theorem same_box (h : Fits o a) :
    (E.run h).box = Wedge.region E.start E.finish (still E.left) (still E.right) := rfl

end Study

end Kasumi.Impact
#print axioms Kasumi.Impact.Bench.matched
#print axioms Kasumi.Impact.Bench.quiet
#print axioms Kasumi.Impact.incident_eq
#print axioms Kasumi.Impact.Bench.transmission
#print axioms Kasumi.Impact.Bench.speed
#print axioms Kasumi.Impact.Bench.time
#print axioms Kasumi.Impact.Bench.back
#print axioms Kasumi.Impact.Bench.match_speed
#print axioms Kasumi.Impact.Bench.positive
#print axioms Kasumi.Impact.Study.valid
#print axioms Kasumi.Impact.Study.events
#print axioms Kasumi.Impact.Study.same_box
