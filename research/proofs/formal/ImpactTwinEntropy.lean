import ImpactTwinHeat

/-! Entropy production has five nonshock entries, since it includes
Fourier conduction. Their equality survives arbitrary test weights.
The possible front discrepancy has the same spatial support as the
shock heat discrepancy, with its own entropy coefficient. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}

theorem production_front (d : Setup) (u : Window S) (φ : Bool → Scalar) :
    Solution.production d u φ 0 = Second.totalFront u φ := by
  unfold Solution.production
  split <;> rfl

theorem except_front {x y a b c d e : ℝ} (i : Fin 6) (hi : i ≠ 0) :
    ![x,a,b,c,d,e] i = ![y,a,b,c,d,e] i := by
  fin_cases i <;> first | rfl | exact (hi rfl).elim

namespace Common

variable (p : Common S T)
include p

theorem materials : S.material = T.material := by
  funext z
  simp only [Stack.material,p.time,p.depth,p.speed,p.water]

theorem zones :
    Second.liquidZone S = Second.liquidZone T ∧
    Second.solidZone S = Second.solidZone T := by
  constructor <;> funext z <;>
    simp only [Second.liquidZone,Second.solidZone,reverseLine,p.liquid,p.solid,p.load,
      p.time,p.depth,p.speed,p.water]

theorem membership (z : X) : Release.Second.inFan S z ↔ Release.Second.inFan T z := by
  simp only [Release.Second.inFan,reverseLine,Release.forward,p.time,p.depth,p.water,p.load]

theorem terms (d : Setup) (j : Bool) (c : Fin 4) :
    Second.term d j S c = Second.term d j T c ∧
    Release.Second.term d j S c = Release.Second.term d j T c := by
  have he : Second.term d j S c = Second.term d j T c := by
    funext z
    simp only [Second.term,p.materials,p.zones.1,p.zones.2,p.solid]
  refine ⟨he,?_⟩
  funext z
  simp only [Release.Second.term,he,p.membership,p.time,p.depth,p.water]

variable (w : Shared u v)
include w

theorem entropy_components (d : Setup) (φ : Bool → Scalar) (c : Fin 4) :
    Second.component d u c φ = Second.component d v c φ ∧
    Release.Second.component d u c φ = Release.Second.component d v c φ := by
  simp only [Second.component,Release.Second.component,Second.amount,Release.Second.amount,
    w.box,(fun j => (p.terms d j c).1),(fun j => (p.terms d j c).2),and_self]

theorem entropy_joint (d : Setup) (φ : Bool → Scalar) :
    Second.totalJoint d u φ = Second.totalJoint d v φ ∧
    Release.Second.totalJoint d u φ = Release.Second.totalJoint d v φ := by
  simp only [Second.totalJoint,Release.Second.totalJoint,Second.interfaceProduction,
    Release.Second.interfaceProduction,Release.throughout,Release.early,timeline,
    waiting,Film.crossing,coupled,Release.upstream,Second.interfaceOn,
    p.time,p.liquid,p.depth,p.water,p.travel_eq,p.return_eq,p.support_eq w,
    p.moving_eq w,p.ahead_eq w,reverseLine,p.load,w.start,w.finish,and_self]

theorem entropy_nonshock (d : Setup) (φ : Bool → Scalar) (i : Fin 6) (hi : i ≠ 0) :
    Solution.production d u φ i = Solution.production d v φ i := by
  rw [Solution.production,Solution.production,p.delta]
  split <;> simp only [Release.Second.entries,Second.entries,
    (fun c => (p.entropy_components w d φ c).1),(fun c => (p.entropy_components w d φ c).2),
    (p.entropy_joint w d φ).1,(p.entropy_joint w d φ).2]
  all_goals exact except_front i hi

variable (ha : Fits o a) (hb : Fits o b) (hs : S.gas = incident o a) (ht : T.gas = incident o b)
include ha hb hs ht

theorem entropy_localized (j : Bool) (ψ : Scalar) :
    Second.fronts v j ψ - Second.fronts u j ψ =
      span u.start 0 (path 0 0 o.speed) ψ * (b.production o.d - a.production o.d) := by
  rw [Second.fronts,Second.fronts,Window.gasProduction,Window.gasProduction]
  by_cases h : S.water.d ≤ o.d
  · have h' : T.water.d ≤ o.d := by rw [←p.water]; exact h
    have i : S.gas.delta S.liquid.load ≤ 0 :=
      sub_nonpos.mpr (h.trans_eq (congrArg Incident.d hs).symm)
    have k : T.gas.delta T.liquid.load ≤ 0 :=
      sub_nonpos.mpr (h'.trans_eq (congrArg Incident.d ht).symm)
    have hx : S.gas.s = o.speed := (congrArg Incident.s hs).trans ha.s
    have hy : T.gas.s = o.speed := (congrArg Incident.s ht).trans hb.s
    rw [(S.gas.entropy_release _ i).2,(T.gas.entropy_release _ k).2,hx,hy,
      mul_zero,mul_zero,add_zero,add_zero]
    simp only [Window.liquidProduction,w.start,w.finish,p.time,p.depth,p.water,p.load,
      p.liquid,hs,ht,incident]
    ring
  have eq := p.compression_unique ha hb hs ht (lt_of_not_ge h)
  simp only [Window.liquidProduction,w.start,w.finish,p.time,p.depth,p.water,p.load,
    p.liquid,hs,ht,eq,sub_self,mul_zero]

theorem entropy_gap (d : Setup) (φ : Bool → Scalar) :
    Solution.production d v φ 0 - Solution.production d u φ 0 =
      incidentWeight o u.start φ * (b.production o.d - a.production o.d) := by
  rw [production_front,production_front,Second.totalFront,Second.totalFront,incidentWeight]
  simp only [both]
  linear_combination 2 * p.entropy_localized w ha hb hs ht false (φ false) +
    2 * p.entropy_localized w ha hb hs ht true (φ true)

end Common

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.production_front
#print axioms Kasumi.Impact.Echo.except_front
#print axioms Kasumi.Impact.Echo.Common.materials
#print axioms Kasumi.Impact.Echo.Common.zones
#print axioms Kasumi.Impact.Echo.Common.membership
#print axioms Kasumi.Impact.Echo.Common.terms
#print axioms Kasumi.Impact.Echo.Common.entropy_components
#print axioms Kasumi.Impact.Echo.Common.entropy_joint
#print axioms Kasumi.Impact.Echo.Common.entropy_nonshock
#print axioms Kasumi.Impact.Echo.Common.entropy_localized
#print axioms Kasumi.Impact.Echo.Common.entropy_gap
