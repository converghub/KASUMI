import ImpactBench

/-! All currents, internal energy, stress, velocity gradients, material
data carried by the body, and heat flux remain visible. Only temperature
is erased from the dependent fields. We keep it upstream as a datum. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge

def mask (b : Body) : Body := { b with θ := fun _ => 0 }

theorem channel_mask (b : Body) (j : Channel) : j.flow (mask b) = j.flow b := by
  cases j <;> rfl

variable {a b : Fluid} {o : Shot}

theorem branch_eq (hr : a.ρ = b.ρ) (hp : a.p = b.p)
    (he : internal a = internal b) (ht : temperature a = temperature b)
    (u : ℝ) (w : Scalar) : Pulse.branch a u w = Pulse.branch b u w := by
  have h : a.P - a.g.pInf = b.P - b.g.pInf := by simp [Fluid.P,hp]
  unfold Pulse.branch Pulse.body
  unfold internal at he
  unfold temperature at ht
  simp only [h,he,ht]
  rw [hr]

theorem branch_mask (hr : a.ρ = b.ρ) (hp : a.p = b.p)
    (he : internal a = internal b) (u : ℝ) (w : Scalar) :
    mask (Pulse.branch a u w) = mask (Pulse.branch b u w) := by
  have h : a.P - a.g.pInf = b.P - b.g.pInf := by simp [Fluid.P,hp]
  unfold internal at he
  simp only [mask,Pulse.branch,Pulse.body,h,he]
  rw [hr]

variable (B : Bench o) (ha : Fits o a) (hb : Fits o b)

namespace Bench

theorem air : (B.data ha).air = (B.data hb).air :=
  branch_eq (ha.density.trans hb.density.symm) (ha.pressure.trans hb.pressure.symm)
    (ha.energy.trans hb.energy.symm) (ha.warm.trans hb.warm.symm) _ _

theorem seen :
    mask (B.data ha).incident = mask (B.data hb).incident := by
  let f := amplify B.f o.r
  have eqn {x : Fluid} (h : Fits o x) :
      (B.data h).incident = Pulse.branch (x.post o.d o.rise.le) o.piston
        (signal f 0 0 1 o.piston) := by
    change Pulse.branch (x.post o.d o.rise.le) (x.v o.d)
      (signal (amplify B.f (x.r o.d)) 0 0 1 (x.v o.d)) = _
    rw [h.r,h.v]
  rw [eqn ha,eqn hb]
  refine branch_mask ?_ ?_ (ha.downstream.trans hb.downstream.symm) _ _
  · change a.ρ * a.r o.d = b.ρ * b.r o.d
    rw [ha.density,hb.density,ha.r,hb.r]
  change a.p + o.d = b.p + o.d
  rw [ha.pressure,hb.pressure]

theorem signal :
    (B.data ha).liquidSignal = (B.data hb).liquidSignal := by
  funext y
  rw [Stack.liquidSignal,Stack.liquidSignal,B.transmission,B.transmission,B.time,B.time]
  rfl

theorem rest : (B.data ha).rest = (B.data hb).rest := by
  rw [Stack.rest,Stack.rest,B.transmission,B.transmission]
  rfl

theorem transmitted : (B.data ha).transmitted = (B.data hb).transmitted := by
  rw [Stack.transmitted,Stack.transmitted,B.transmission,B.transmission,B.time,B.time,
    B.signal ha hb]
  rfl

theorem liquid_track : Window.liquid (B.data ha) = Window.liquid (B.data hb) := by
  rw [Window.liquid,Window.liquid,B.transmission,B.transmission,B.time,B.time,B.speed,B.speed,
    B.signal ha hb]
  rfl

end Bench

variable {B} (E : Study B)

namespace Study

theorem solid : (E.run ha).solid = (E.run hb).solid := by
  rw [Window.solid,Window.solid,Stack.loaded,Stack.loaded,B.time,B.time,B.speed,B.speed]
  rfl

theorem gas {x : Fluid} (h : Fits o x) : (E.run h).gas =
    Row.cell (still E.left) (path 0 0 B.incoming.v) (B.data h).incident := by
  rw [Window.gas,Incident.track,if_pos (B.quiet h),B.transmission]
  rfl

def observe {x : Fluid} (h : Fits o x) := fun z => mask ((E.run h).field z)

theorem before (z : X) :
    mask ((E.run ha).before.atPoint z) = mask ((E.run hb).before.atPoint z) := by
  have hs : (B.data ha).gas.s = (B.data hb).gas.s := ha.s.trans hb.s.symm
  have hd : (B.data ha).depth = (B.data hb).depth := rfl
  simp only [Window.before,Row.atPoint,Row.east,hs,hd,B.air ha hb,B.rest ha hb]
  split_ifs <;> first | rfl | exact B.seen ha hb

theorem during (z : X) :
    mask ((E.run ha).during.atPoint z) = mask ((E.run hb).during.atPoint z) := by
  have hd : (B.data ha).depth = (B.data hb).depth := rfl
  simp only [Window.during,E.gas,Row.atPoint,Row.east,B.transmission,hd,
    B.transmitted ha hb,B.rest ha hb]
  split_ifs <;> first | rfl | exact B.seen ha hb

theorem after (z : X) :
    mask ((E.run ha).after.atPoint z) = mask ((E.run hb).after.atPoint z) := by
  simp only [Window.after,E.gas,Row.atPoint,Row.east,B.liquid_track ha hb,E.solid ha hb]
  split_ifs <;> first | rfl | exact B.seen ha hb

theorem observation :
    E.observe ha = E.observe hb := by
  funext z
  simp only [observe,Window.field,B.time]
  split_ifs
  · exact E.before ha hb z
  · exact E.during ha hb z
  exact E.after ha hb z

theorem currents (j : Channel) : (E.run ha).flux j = (E.run hb).flux j := by
  funext k z
  have eqn := congrFun (E.observation ha hb) z
  unfold Window.flux
  rw [←channel_mask,←channel_mask ((E.run hb).field z)]
  rw [Study.observe,Study.observe] at eqn
  rw [eqn]

theorem heat_order (h : a.g.γ < b.g.γ) : (E.run ha).events < (E.run hb).events := by
  rw [E.events,E.events]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (ha.heat_strict hb h) (neg_pos.mpr E.early)) _

theorem heat_injective : (E.run ha).events = (E.run hb).events ↔ a = b := by
  rw [E.events,E.events,add_left_inj,mul_right_inj' (neg_pos.mpr E.early).ne',ha.heat_iff hb]

end Study

end Kasumi.Impact
#print axioms Kasumi.Impact.channel_mask
#print axioms Kasumi.Impact.branch_eq
#print axioms Kasumi.Impact.branch_mask
#print axioms Kasumi.Impact.Bench.air
#print axioms Kasumi.Impact.Bench.seen
#print axioms Kasumi.Impact.Bench.signal
#print axioms Kasumi.Impact.Bench.rest
#print axioms Kasumi.Impact.Bench.transmitted
#print axioms Kasumi.Impact.Bench.liquid_track
#print axioms Kasumi.Impact.Study.solid
#print axioms Kasumi.Impact.Study.gas
#print axioms Kasumi.Impact.Study.before
#print axioms Kasumi.Impact.Study.during
#print axioms Kasumi.Impact.Study.after
#print axioms Kasumi.Impact.Study.observation
#print axioms Kasumi.Impact.Study.currents
#print axioms Kasumi.Impact.Study.heat_order
#print axioms Kasumi.Impact.Study.heat_injective
