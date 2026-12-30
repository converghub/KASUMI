import ImpactCoarseGain
import ImpactTwinGas

/-! A complementary mechanism at the incident shock. A cell intersected
at the first instant can lie wholly in a regular gas branch at the last.
Its initial normal excess is first order in width. Continuity of the
terminal transverse signal suffices to force a strictly smaller excess. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Finset

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def launch := S.gas.s * w.start
def trailing := S.gas.rear S.liquid.load * w.finish
def tailSignal (y : ℝ) := S.gasSignal (y - S.gas.v * w.finish)

theorem launch_neg : launch w < 0 := mul_neg_of_pos_of_neg S.gas.speed_pos w.early

theorem tail_continuous : Continuous (tailSignal w) :=
  S.gas_signal.continuous.comp (continuous_id.sub continuous_const)

theorem unreturned (p : Vec) (hx : p 0 ≤ trailing w) :
    Solution.field d w b i (embed w.finish p) = S.incident := by
  have ht := S.time_pos.trans w.late
  have hq := S.gas.rear_order S.liquid.load
  have hg : p 0 ≤ S.gas.tip S.liquid.load * w.finish :=
    hx.trans (mul_le_mul_of_nonneg_right hq.1 ht.le)
  have hs : p 0 ≤ pos (path 0 0 S.water.v) w.finish := by
    rw [path_pos,zero_add,sub_zero,Stack.water,Incident.transmit_v]
    exact hg.trans (mul_le_mul_of_nonneg_right hq.2.le ht.le)
  rw [←Solution.field_phase,Echo.gas_selection d w b ht le_rfl hs]
  change w.gas.atPoint (embed w.finish p) = _
  rw [Window.gas,Incident.track]
  split
  · rfl
  unfold trailing at hx
  simp only [Incident.packet,Row.atPoint,Row.east,path_pos,zero_add,sub_zero,
    show embed w.finish p 0 = w.finish from rfl,show embed w.finish p 1 = p 0 from rfl,
    if_pos hg,if_pos hx]
  rfl

variable {l r H ε : ℝ}

theorem trailing_state (hr : r ≤ trailing w) :
    let f := stateAt d w b i w.finish
    ∀ᵐ p ∂slab l r, f.ρ p = S.gas.post.ρ ∧ f.v 0 p = S.gas.v ∧
      f.v 1 p = 0 ∧ f.v 2 p = tailSignal w (p 0) := by
  intro f
  filter_upwards [slab_ae l r] with p hp
  simp only [f,stateAt,snapshot,unreturned d w b i p (hp.2.1.trans hr)]
  refine ⟨rfl,rfl,rfl,?_⟩
  change S.gasSignal (1 * (p 0 - 0 - S.gas.v * (w.finish - 0))) = _
  rw [one_mul,sub_zero,sub_zero]
  rfl

theorem terminal_quiet (h : S.Oriented) (hl : w.left ≤ l) (hr : r ≤ w.right)
    (hw : l ≤ r) (he : r ≤ trailing w) (c : ℝ)
    (hv : ∀ y ∈ Set.Icc l r, |tailSignal w y - c| ≤ ε) :
    hidden (stateAt d w b i w.finish) (slab l r) ≤ S.gas.post.ρ * (r-l) * ε^2 / 2 := by
  have ht := trailing_state d w b i (l := l) he
  have hm := moments_mono (actual_moments d w b i h ⟨(ordered_time w).le,le_rfl⟩)
    (slab_mono hl hr)
  have hq : ∀ᵐ p ∂slab l r, |(stateAt d w b i w.finish).v 2 p - c| ≤ ε := by
    filter_upwards [ht,slab_ae l r] with p hp hx
    rw [hp.2.2.2]
    exact hv _ ⟨hx.1.le,hx.2.1⟩
  rw [collapse_axis hm (ht.mono fun _ a => a.2.1) (ht.mono fun _ a => a.2.2.1)]
  have hu := oscillation_bound hm 2 c ε hq
  rwa [constant_mass (ht.mono fun _ a => a.1),slab_volume hw] at hu

theorem initial_peak (h : S.Oriented) (hh : 0 < H)
    (hl : w.left ≤ l) (hr : r ≤ 0)
    (he : launch w-l = leftOpt (compressionFront S.gas) H)
    (hf : r-launch w = rightOpt (compressionFront S.gas) H) :
    peak (compressionFront S.gas) * H ≤ hidden (stateAt d w b i w.start) (slab l r) := by
  obtain ⟨ha,hb,_⟩ := optimal_split (compressionFront S.gas) H hh
  have hw := slab_cut_volumes (sub_nonneg.mp (he.symm ▸ ha.le : 0 ≤ launch w - l))
    (sub_nonneg.mp (hf.symm ▸ hb.le : 0 ≤ r-launch w))
  have hc := layer_mono (gas_layer d w b i h ⟨le_rfl,w.early.le⟩) (slab_mono hl hr)
  have hv : variance (stateAt d w b i w.start) (slab l r) 0 =
      jumpCost (compressionFront S.gas) ((slab l r).real (Plane (launch w)))
        ((slab l r).real (Plane (launch w))ᶜ) := cut_variance hc.moments hc.cut
  rw [hw.1,hw.2,he,hf,peak_attained _ hh] at hv
  rw [←hv]
  exact single_le_sum (f := variance (stateAt d w b i w.start) (slab l r))
    (fun k _ => variance_nonneg hc.moments k) (mem_univ 0)

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.launch_neg
#print axioms Kasumi.Impact.Coarse.tail_continuous
#print axioms Kasumi.Impact.Coarse.unreturned
#print axioms Kasumi.Impact.Coarse.trailing_state
#print axioms Kasumi.Impact.Coarse.terminal_quiet
#print axioms Kasumi.Impact.Coarse.initial_peak
