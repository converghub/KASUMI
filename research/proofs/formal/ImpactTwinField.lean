import ImpactTwin
import ImpactActual

/-! The equal subexperiment includes both material layers, all
constituents, their temperatures and every tie in those layers.
The contact belongs to the gas and is deliberately excluded. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}

def downstream (S : Stack) (z : X) :=
  (if z 0 ≤ 0 then 0 else pos (path 0 0 S.water.v) (z 0)) < z 1

namespace Common

variable (p : Common S T)
include p

theorem domain (z : X) : downstream S z ↔ downstream T z := by
  rw [downstream,downstream,p.water]

theorem travel_eq : travel S = travel T := by
  rw [travel,travel,p.liquid,p.water,p.depth]

theorem return_eq : returnFlow S = returnFlow T := by
  simp only [returnFlow,reverseLine,aligned,p.water,p.load,p.depth,p.time,p.speed]

theorem moving_eq (w : Shared u v) : moving u = moving v := by
  simp only [moving,aligned,p.depth,p.time,p.solid,p.speed,w.right]

theorem support_eq (w : Shared u v) : support u = support v := by
  rw [support,support,p.depth,p.solid,w.right]

theorem fan_eq (w : Shared u v) :
    Release.fanRegion u = Release.fanRegion v := by
  simp only [Release.fanRegion,reverseLine,Release.forward,p.water,p.load,p.depth,p.time,w.finish]

theorem ahead_eq (w : Shared u v) : Release.downstream u = Release.downstream v := by
  simp only [Release.downstream,Release.forward,aligned,p.depth,p.time,p.water,p.load,p.speed,
    p.moving_eq w]

theorem pair_eq (d : Setup) (j : Bool) (w : Shared u v) {z : X} (hz : downstream S z) :
    Solution.pair d u j z = Solution.pair d v j z := by
  have hr : downstream T z := (p.domain z).mp hz
  unfold downstream at hr
  have he := u.gas_ends.2.1
  have hf := v.gas_ends.2.1
  simp only [Solution.pair,ite_apply,Release.fieldPair,fieldPair,p.delta,p.time]
  by_cases ht : z 0 ≤ 0
  · rw [if_pos ht] at hr
    simp only [if_pos (ht.trans T.time_pos.le),if_pos ht,waiting,initialGas,ribbonPair,
      sheet,Row.east,still_pos,if_neg (not_le.mpr hr),p.liquid,p.depth,p.support_eq w]
  rw [if_neg ht] at hr
  simp only [if_neg ht,Film.crossing,coupled,Release.afterPair,Release.upstream,ribbonPair,
    sheet,Row.east,he,hf,p.water,if_neg (not_le.mpr hr),p.travel_eq,p.support_eq w,
    p.return_eq,p.moving_eq w,p.ahead_eq w,Release.fanPair,Release.forward,reverseLine,
    p.depth,p.time,p.load]

theorem field_eq (d : Setup) (j i : Bool) (w : Shared u v) {z : X} (hz : downstream S z) :
    Solution.field d u j i z = Solution.field d v j i z := by
  rw [←Solution.field_phase,←Solution.field_phase,p.pair_eq d j w hz]

theorem sample_eq (d : Setup) (j i : Bool) (w : Shared u v) {z : X} (hz : downstream S z) :
    sample (record d u) j i z = sample (record d v) j i z := by
  rw [Solution.observation,Solution.observation,p.field_eq d j i w hz]

theorem currents (d : Setup) (j i : Bool) (w : Shared u v) {z : X}
    (hz : downstream S z) (c : Channel) :
    c.flow (sample (record d u) j i z) = c.flow (Solution.field d v j i z) := by
  rw [p.sample_eq d j i w hz,Solution.all_currents]

end Common

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.Common.domain
#print axioms Kasumi.Impact.Echo.Common.travel_eq
#print axioms Kasumi.Impact.Echo.Common.return_eq
#print axioms Kasumi.Impact.Echo.Common.moving_eq
#print axioms Kasumi.Impact.Echo.Common.support_eq
#print axioms Kasumi.Impact.Echo.Common.fan_eq
#print axioms Kasumi.Impact.Echo.Common.ahead_eq
#print axioms Kasumi.Impact.Echo.Common.pair_eq
#print axioms Kasumi.Impact.Echo.Common.field_eq
#print axioms Kasumi.Impact.Echo.Common.sample_eq
#print axioms Kasumi.Impact.Echo.Common.currents
