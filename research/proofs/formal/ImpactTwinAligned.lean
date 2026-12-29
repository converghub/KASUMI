import ImpactTwinGauge
import ImpactIndistinguishable

/-! Two experiments with identical controls, observation box and shot.
No ordering of the gas exponents or equality of arrival times is required
in the definition. Equal arrival times imply equal transmitted states. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film

structure Aligned (d : Setup) (o : Shot) (a b : Fluid)
    {S T : Stack} (u : Window S) (v : Window T) : Prop where
  first : Fits o a
  second : Fits o b
  gas : S.gas = incident o a
  other : T.gas = incident o b
  liquid : S.liquid = T.liquid
  solid : S.solid = T.solid
  depth : S.depth = T.depth
  signal : S.f = T.f
  rest : S.g = T.g
  shared : Shared u v
  oriented : S.Oriented
  stable : T.Oriented
  thermal : d.start ≤ u.start

variable {d : Setup} {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}

theorem stack_eq (h₁ : S.gas = T.gas) (h₂ : S.liquid = T.liquid)
    (h₃ : S.solid = T.solid) (h₄ : S.depth = T.depth) (h₅ : S.f = T.f) (h₆ : S.g = T.g) :
    S = T := by
  cases S
  cases T
  rw [Stack.mk.injEq]
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem shared_window_eq {w : Window S} (h : Shared u w) : u = w := by
  cases u
  cases w
  rw [Window.mk.injEq]
  exact ⟨h.start,h.finish,h.left,h.right⟩

theorem record_eq (d : Setup) (h : S = T) (w : Shared u v) :
    record d u = record d v := by
  subst T
  rw [shared_window_eq w]

theorem from_bench {B : Bench o} (ha : Fits o a) (hb : Fits o b) (E : Study B)
    (h : d.start ≤ E.start) : Aligned d o a b (E.run ha) (E.run hb) :=
  ⟨ha,hb,rfl,rfl,rfl,rfl,rfl,rfl,rfl,shared_matched E ha hb,E.valid ha,E.valid hb,h⟩

namespace PairedFilm

theorem aligned (q : PairedFilm d o a b u v) : Aligned d o a b u v :=
  ⟨q.twin.first,q.twin.second,q.twin.gas,q.twin.other,q.twin.common.liquid,
    q.twin.common.solid,q.twin.common.depth,q.twin.signal,q.twin.rest,q.shared,
    q.first.oriented,q.second.oriented,q.first.thermal⟩

end PairedFilm

namespace Aligned

variable (q : Aligned d o a b u v)
include q

theorem reverse : Aligned d o b a v u :=
  ⟨q.second,q.first,q.other,q.gas,q.liquid.symm,q.solid.symm,q.depth.symm,
    q.signal.symm,q.rest.symm,⟨q.shared.start.symm,q.shared.finish.symm,
      q.shared.left.symm,q.shared.right.symm⟩,q.stable,q.oriented,
      q.thermal.trans_eq q.shared.start⟩

theorem identical (h : a = b) : S = T :=
  stack_eq (q.gas.trans (h.symm ▸ q.other.symm)) q.liquid q.solid q.depth q.signal q.rest

theorem downstream_iff : Common S T ↔ S.arrive = T.arrive := by
  refine ⟨Common.time,?_⟩
  intro h
  have e := measured_rise d u
  have k := measured_rise d v
  unfold receivedRise at e k
  rw [show (record d u).arrival = (record d v).arrival from h,q.liquid,q.depth] at e
  exact ⟨q.liquid,q.solid,q.depth,incident_eq q.liquid (e.symm.trans k)⟩

theorem paired (h : S.arrive = T.arrive) (hn : S.liquid.load.Z o.d ≠ o.Z)
    (hg : a.g.γ < b.g.γ) : PairedFilm d o a b u v := by
  have p : Twin o a b S T := ⟨q.downstream_iff.mpr h,q.gas,q.other,q.first,q.second,
    hg,hn,q.signal,q.rest⟩
  exact p.film q.shared d q.oriented q.thermal

theorem matched_capture (hm : S.liquid.load.Z o.d = o.Z) : record d u = record d v := by
  have hp := S.fluid_base
  rw [q.gas] at hp
  rw [Fluid.load_Z] at hm
  let B : Bench o := ⟨S.liquid,S.solid,S.depth,S.deep,hp.symm.trans q.first.pressure,
    S.solid_base,hm,S.f,S.g,S.smooth_f,S.smooth_g⟩
  have hs : S = B.data q.first := stack_eq q.gas rfl rfl rfl rfl rfl
  have ht : T = B.data q.second := stack_eq q.other q.liquid.symm q.solid.symm
    q.depth.symm q.signal.symm q.rest.symm
  have ha : S.arrive = B.arrival := (congrArg Stack.arrive hs).trans (B.time q.first)
  have h₁ : S.back = B.returnTime := (congrArg Stack.back hs).trans (B.back q.first)
  have h₂ : S.water = B.incoming := (congrArg Stack.water hs).trans (B.transmission q.first)
  have h₃ : S.gas.s = o.speed := (congrArg Incident.s q.gas).trans q.first.s
  have h₄ : S.speed = B.front := (congrArg Stack.speed hs).trans (B.speed q.first)
  have h₅ : u.finish ≤ B.returnTime ∨ B.incoming.delta B.load = 0 := by
    rw [←h₁,←h₂]
    exact u.safe
  let E : Study B := ⟨u.start,u.finish,u.left,u.right,u.early,ha.symm.trans_lt u.late,
    h₅,by rw [←h₃]; exact u.initial,by rw [←ha]; exact u.final,by rw [←h₄]; exact q.oriented⟩
  have e : Shared u (E.run q.first) := ⟨rfl,rfl,rfl,rfl⟩
  have k : Shared v (E.run q.second) :=
    ⟨q.shared.start.symm,q.shared.finish.symm,q.shared.left.symm,q.shared.right.symm⟩
  rw [record_eq d hs e,record_eq d ht k,same_capture d E q.first q.second]

end Aligned

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stack_eq
#print axioms Kasumi.Impact.Echo.shared_window_eq
#print axioms Kasumi.Impact.Echo.record_eq
#print axioms Kasumi.Impact.Echo.from_bench
#print axioms Kasumi.Impact.Echo.PairedFilm.aligned
#print axioms Kasumi.Impact.Echo.Aligned.reverse
#print axioms Kasumi.Impact.Echo.Aligned.identical
#print axioms Kasumi.Impact.Echo.Aligned.downstream_iff
#print axioms Kasumi.Impact.Echo.Aligned.paired
#print axioms Kasumi.Impact.Echo.Aligned.matched_capture
