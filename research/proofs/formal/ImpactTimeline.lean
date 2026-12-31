import ImpactWindow

/-! All rows in physical coordinates. The same liquid profile is used
at the transmitted front and again at the solid, after a change of origin.
Both material interfaces allow tangential slip without friction. -/
noncomputable section
namespace Kasumi.Impact.Window
open Coupled Wedge

variable {S : Stack} (w : Window S)

def before : Row :=
  let u := path 0 0 S.gas.s
  let g := (Row.cell (still w.left) u S.incident).join
    (.cell u (still 0) S.air) (S.gas.a.work S.gas.d) (S.gas.a.heat S.gas.d)
  let j := (Row.cell (still 0) (still S.depth) S.rest).join
    (.cell (still S.depth) (still w.right) S.unloaded) 0 0
  g.join j 0 0

def gas : Row :=
  S.gas.track S.liquid.load S.gasSignal 0 0 (still w.left) (path 0 0 S.water.v)

def during : Row :=
  let v := path 0 0 S.water.s
  let j := (Row.cell (path 0 0 S.water.v) v S.transmitted).join
    (.cell v (still S.depth) S.rest) (S.liquid.work S.water.d) (S.liquid.heat S.water.d)
  (w.gas.join j 0 0).join (.cell (still S.depth) (still w.right) S.unloaded) 0 0

def liquid (S : Stack) : Row :=
  S.water.track S.load S.liquidSignal S.depth S.arrive (path 0 0 S.water.v)
    (path S.depth S.arrive S.speed)

def solid : Row :=
  let h := path S.depth S.arrive S.solid.c
  (Row.cell (path S.depth S.arrive S.speed) h S.loaded).join
    (.cell h (still w.right) S.unloaded) (S.solid.p*S.speed) 0

def after : Row := (w.gas.join (liquid S) 0 0).join w.solid 0 0

theorem resting {a b : ℝ} :
    Panel a b (still S.depth) (still w.right) S.unloaded :=
  (solid_smooth S.solid S.solid.speed).panel
    (fun _ _ => by rw [still_pos,still_pos]; exact w.right_gt.le)

theorem before_valid : w.before.valid w.start 0 := by
  have m : Ordered w.start 0 (still 0) (still S.depth) := by
    intro _ _
    rw [still_pos,still_pos]
    exact S.deep.le
  refine ⟨⟨(S.gas.before_smooth S.gasSignal 0 0 S.gas_signal).panel w.incoming.1,
    (S.gas.incoming_smooth S.f 0 0 S.smooth_f).panel w.incoming.2,rfl,?_⟩,
    ⟨(S.water.incoming_smooth S.g 0 0 S.smooth_g).panel m,w.resting,rfl,
      fun z _ _ => (S.solid_contact z).1⟩,rfl,fun z _ _ => (S.air_contact z).1⟩
  exact fun _ _ hz => (S.gas.prograde S.f 0 0 hz).1

theorem gas_ends : w.gas.west = still w.left ∧ w.gas.east = path 0 0 S.water.v ∧
    w.gas.first = S.incident ∧ w.gas.last = S.gasStar :=
  S.gas.track_ends _ _ _ _ _ _

theorem gas_valid {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ w.finish) : w.gas.valid a b := by
  refine S.gas.track_valid _ _ _ _ _ _ S.gas_signal ha ?_
    (fun h => w.reflected h ha hb) (paths_ordered ?_ ha)
  · intro _ y hy
    rw [still_pos,path_pos,zero_add,sub_zero]
    exact w.left_neg.le.trans (mul_nonneg S.water.pos.le (ha.trans hy.1))
  rw [Stack.water,Incident.transmit_v]
  exact (S.gas.rear_order S.liquid.load).2.le

theorem during_valid : w.during.valid 0 S.arrive := by
  obtain ⟨hl,hr⟩ := front (S := S)
  refine ⟨⟨w.gas_valid le_rfl w.late.le,
    ⟨(S.water.before_smooth _ _ _ S.liquid_signal).panel hl,
      (S.water.incoming_smooth S.g 0 0 S.smooth_g).panel hr,rfl,
      fun z _ hz => S.forward hz⟩,w.gas_ends.2.1,?_⟩,w.resting,rfl,
      fun z _ _ => (S.solid_contact z).1⟩
  change OnFace 0 w.gas.east w.gas.last S.transmitted 0 0
  rw [w.gas_ends.2.1,w.gas_ends.2.2.2]
  exact fun z _ _ => (S.coupled_liquid z).1

theorem liquid_ends : (liquid S).west = path 0 0 S.water.v ∧
    (liquid S).east = path S.depth S.arrive S.speed ∧
    (liquid S).first = S.transmitted ∧ (liquid S).last = S.liquidStar :=
  S.water.track_ends _ _ _ _ _ _

theorem liquid_valid : (liquid S).valid S.arrive w.finish :=
  S.water.track_valid _ _ _ _ _ _ S.liquid_signal le_rfl w.quiet w.before_return
    (paths_ordered (S.water.rear_order S.load).2.le le_rfl)

theorem solid_valid (h : S.Oriented) : w.solid.valid S.arrive w.finish :=
  ⟨(solid_smooth S.solid h).panel (paths_ordered h.le le_rfl),
    (solid_smooth S.solid S.solid.speed).panel w.wave,rfl,fun z _ _ => S.solid_wave h z⟩

theorem after_valid (h : S.Oriented) : w.after.valid S.arrive w.finish := by
  refine ⟨⟨w.gas_valid S.time_pos.le le_rfl,w.liquid_valid,
    w.gas_ends.2.1.trans (liquid_ends (S := S)).1.symm,?_⟩,w.solid_valid h,(liquid_ends (S := S)).2.1,?_⟩
  · change OnFace S.arrive w.gas.east w.gas.last (liquid S).first 0 0
    rw [w.gas_ends.2.1,w.gas_ends.2.2.2,(liquid_ends (S := S)).2.2.1]
    exact fun z _ _ => (S.coupled_liquid z).1
  change OnFace S.arrive (liquid S).east (liquid S).last S.loaded 0 0
  rw [(liquid_ends (S := S)).2.1,(liquid_ends (S := S)).2.2.2]
  exact fun z _ _ => (S.coupled_solid h z).1

end Kasumi.Impact.Window
#print axioms Kasumi.Impact.Window.resting
#print axioms Kasumi.Impact.Window.before_valid
#print axioms Kasumi.Impact.Window.gas_ends
#print axioms Kasumi.Impact.Window.gas_valid
#print axioms Kasumi.Impact.Window.during_valid
#print axioms Kasumi.Impact.Window.liquid_ends
#print axioms Kasumi.Impact.Window.liquid_valid
#print axioms Kasumi.Impact.Window.solid_valid
#print axioms Kasumi.Impact.Window.after_valid
