import ImpactTwinGas
import ImpactTwinEdges
import ImpactTwinStrip

/-! The detector sees identical initial records. A single sample
at the gas side of the moving contact separates the two releases.
The signal persists on an open strip of positive volume. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film MeasureTheory

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T} {z : X}

theorem gas_sample (d : Setup) (u : Window S) (j i : Bool)
    (hn : S.gas.delta S.liquid.load < 0) (ht : 0 < z 0) (he : z 0 ≤ u.finish)
    (hx : z 1 ≤ S.water.v * z 0) :
    sample (record d u) j i z =
      mask (if z 1 ≤ S.gas.tip S.liquid.load * z 0 then
        if z 1 ≤ S.gas.rear S.liquid.load * z 0 then S.incident
        else Fan.Shear.body S.gas.post S.gas.v S.gasSignal 0 0
      else S.gasStar) := by
  have hy : z 1 ≤ pos (path 0 0 S.water.v) (z 0) := by
    rw [path_pos,zero_add,sub_zero]
    exact hx
  rw [Solution.observation,←Solution.field_phase,gas_selection d u j ht he hy]
  change mask (u.gas.atPoint z) = _
  simp only [Window.gas,Incident.track,if_neg hn.ne,Incident.packet,Row.atPoint,
    Row.east,Incident.middle,if_pos hn,path_pos,zero_add,sub_zero]
  rfl

theorem plateau (d : Setup) (u : Window S) (j i : Bool)
    (hn : S.gas.delta S.liquid.load < 0) (ht : 0 < z 0) (he : z 0 ≤ u.finish)
    (hl : S.gas.tip S.liquid.load * z 0 < z 1) (hx : z 1 ≤ S.water.v * z 0) :
    (sample (record d u) j i z).ρ z = (S.gas.out S.liquid.load).ρ := by
  rw [gas_sample d u j i hn ht he hx,if_neg (not_le.mpr hl)]
  rfl

namespace Twin

variable (p : Twin o a b S T)
include p

theorem upstream : S.air = T.air := by
  rw [Stack.air,Stack.air,p.gas,p.other,p.signal]
  exact branch_eq (p.first.density.trans p.second.density.symm)
    (p.first.pressure.trans p.second.pressure.symm) (p.first.energy.trans p.second.energy.symm)
    (p.first.warm.trans p.second.warm.symm) _ _

theorem incoming : mask S.incident = mask T.incident := by
  have hf : S.gasSignal = T.gasSignal := by
    simp only [Stack.gasSignal,Incident.amplify,p.gas,p.other,incident,p.first.r,p.second.r,p.signal]
  rw [Stack.incident,Stack.incident,hf,p.gas,p.other,Incident.before,Incident.before,
    show (incident o a).v = o.piston from p.first.v,show (incident o b).v = o.piston from p.second.v]
  refine branch_mask ((post_density p.first).trans (post_density p.second).symm)
    ?_ (p.first.downstream.trans p.second.downstream.symm) _ _
  change a.p + o.d = b.p + o.d
  rw [p.first.pressure,p.second.pressure]

theorem early (w : Shared u v) (d : Setup) :
    (record d u).before = (record d v).before := by
  have hs : S.gas.s = T.gas.s := by
    rw [p.gas,p.other]
    exact p.first.s.trans p.second.s.symm
  funext j i
  simp only [record,waiting,initialGas,sheet,erase,p.upstream,p.incoming,hs,w.left,
    p.common.liquid,p.common.depth,p.common.support_eq w]

theorem unobserved (w : Shared u v) (d : Setup) (j i : Bool) (he : z 0 ≤ u.finish)
    (hx : z 0 ≤ 0 ∨ z 1 ≤ T.gas.rear T.liquid.load * z 0 ∨ S.water.v * z 0 < z 1) :
    sample (record d u) j i z = sample (record d v) j i z := by
  by_cases h : z 0 ≤ 0
  · have hu : z 0 ≤ (record d u).arrival := h.trans S.time_pos.le
    have hv : z 0 ≤ (record d v).arrival := h.trans T.time_pos.le
    rw [sample,sample,if_pos hu,if_pos hv,if_pos h,if_pos h,p.early w d]
  have ht := lt_of_not_ge h
  rcases hx.resolve_left h with l|r
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := p.nested
    have H {r s : ℝ} (hr : z 1 ≤ r*z 0) (hs : r < s) : z 1 ≤ s*z 0 :=
      hr.trans (mul_le_mul_of_nonneg_right hs.le ht.le)
    have l' := H l h₁
    have m := H l' h₂
    have n := H m h₃
    have k := H n h₄
    rw [gas_sample d u j i p.released.1 ht he k,if_pos m,if_pos l',
      gas_sample d v j i p.released.2 ht (he.trans_eq w.finish)
        (by rw [←p.common.water]; exact k),if_pos n,if_pos l,p.incoming]
  exact p.common.sample_eq d j i w (by rw [downstream,if_neg h,path_pos,zero_add,sub_zero]; exact r)

theorem sample_density (w : Shared u v) (d : Setup) (j i : Bool)
    (ht : 0 < z 0) (he : z 0 ≤ u.finish)
    (hl : T.gas.tip T.liquid.load * z 0 < z 1) (hx : z 1 ≤ S.water.v * z 0) :
    (sample (record d v) j i z).ρ z < (sample (record d u) j i z).ρ z := by
  rw [plateau d u j i p.released.1 ht he ((mul_lt_mul_of_pos_right p.tips ht).trans hl) hx,
    plateau d v j i p.released.2 ht (he.trans_eq w.finish) hl
      (by rw [←p.common.water]; exact hx)]
  exact p.density

theorem contact_density (w : Shared u v) (d : Setup) (j i : Bool)
    (ht : 0 < z 0) (he : z 0 ≤ u.finish) (hx : z 1 = S.water.v * z 0) :
    (sample (record d v) j i z).ρ z < (sample (record d u) j i z).ρ z :=
  p.sample_density w d j i ht he
    ((mul_lt_mul_of_pos_right p.nested.2.2.2 ht).trans_eq hx.symm) hx.le

theorem density_volume (w : Shared u v) (d : Setup) (h : S.Oriented)
    {start finish : ℝ} (hp : 0 ≤ start) (hf : start < finish) (he : finish ≤ u.finish) :
    0 < volume (u.box ∩ {z | start < z 0 ∧ z 0 < finish ∧ ∀ j i,
      (sample (record d v) j i z).ρ z < (sample (record d u) j i z).ρ z}) := by
  obtain ⟨_,ha,hb,hc⟩ := p.nested
  apply strip_volume u h p.released.1 hp hf he (ha.trans hb).le hc le_rfl
  intro z hz hz' hl hx j i
  exact p.sample_density w d j i (hp.trans_lt hz) (hz'.le.trans he) hl hx.le

theorem different (w : Shared u v) (d : Setup) :
    record d u ≠ record d v := by
  intro e
  let y : X := ![S.arrive,S.water.v*S.arrive,1/2,1/2]
  have ht := p.contact_density w d false false (z := y) S.time_pos u.late.le rfl
  rw [e] at ht
  exact lt_irrefl _ ht

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.gas_sample
#print axioms Kasumi.Impact.Echo.plateau
#print axioms Kasumi.Impact.Echo.Twin.upstream
#print axioms Kasumi.Impact.Echo.Twin.incoming
#print axioms Kasumi.Impact.Echo.Twin.early
#print axioms Kasumi.Impact.Echo.Twin.unobserved
#print axioms Kasumi.Impact.Echo.Twin.sample_density
#print axioms Kasumi.Impact.Echo.Twin.contact_density
#print axioms Kasumi.Impact.Echo.Twin.density_volume
#print axioms Kasumi.Impact.Echo.Twin.different
