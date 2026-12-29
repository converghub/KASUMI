import ImpactReleaseDuration

/-! Time-integrated heating formulas with the exact fan correction.
There is no correction to drag, which operates even inside the fan. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S)

include d in
theorem reduction (h : S.Oriented) (hn : Expanding S) {f : ℝ → ℝ} (hf : Continuous f) :
    throughout w (fun a e T => distributed a e T (fun z => f (z 0))) =
    throughout w (fun a e => water (duration a e f)) := by
  rw [throughout,early,throughout,early,
    water_reduction (waiting_valid d w) w.early.le hf,
    water_reduction (crossing_valid d w) S.time_pos.le hf,
    water_reduction (before_valid d w hn) w.late.le hf,
    water_reduction (ahead_valid d w h) w.late.le hf]

theorem drag_total (h : S.Oriented) (hn : Expanding S) :
    throughout w (fun a e => dragLoss d a e ones) + middleDrag d w ones = dragTotal d w := by
  have hc : Continuous (fun t => drift d t ^ 2) := by unfold drift; fun_prop
  have hm := water_duration w hn hc
  rw [←reduction d w h hn hc,drift_integral d w.start] at hm
  have hb := fan_marginal S.water.post S.water.v S.depth S.arrive (S.water.range S.load)
    hn w.late.le (fun t => drift d t^2)
  simp only [throughout,early,middleDrag,fanDrag,fanDensity,dragLoss,both,ones,Pi.one_apply,
    one_mul,dragTotal,hb,uptake] at hm ⊢
  linear_combination 4 * hm

def liquidTotal := 4 * exposure w * fluidRate d
def slipTotal := 4 * exposure w * jointRate d

theorem liquid_total (h : S.Oriented) (hn : Expanding S) :
    throughout w (fun a e => liquidLoss d a e ones) = liquidTotal d w := by
  have hm := (reduction d w h hn (f := 1) continuous_const).trans (duration_one w hn)
  simp only [throughout,early,liquidLoss,both,ones,liquidTotal] at hm ⊢
  linear_combination 4 * fluidRate d * hm

theorem solid_total (h : S.Oriented) (hn : Expanding S) :
    throughout w (fun a e => solidLoss d a e ones) = solidTotal d w := by
  have hm := steel_duration w h (f := fun _ => 1) continuous_const
  have hf : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
  rw [time_integral,throughout,early,
    ←steel_reduction (waiting_valid d w) w.early.le hf,
    ←steel_reduction (crossing_valid d w) S.time_pos.le hf,
    ←steel_reduction (before_valid d w hn) w.late.le hf,
    ←steel_reduction (ahead_valid d w h) w.late.le hf] at hm
  simp only [throughout,early,solidLoss,both,ones,solidTotal] at hm ⊢
  linear_combination 4 * solidRate d * hm

theorem slip_total (hn : Expanding S) :
    throughout w (fun a e => slipLoss d a e ones) = slipTotal d w := by
  have hm := duration_one w hn
  have hs {a e : ℝ} (h : a ≤ e) : seamArea a e ones = duration a e 1 :=
    funext fun l => funext (joint_time h l)
  simp only [throughout,early,slipLoss,hs w.early.le,hs S.time_pos.le,hs w.late.le,slipTotal] at hm ⊢
  linear_combination 4 * jointRate d * hm

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.reduction
#print axioms Kasumi.Impact.Film.Release.drag_total
#print axioms Kasumi.Impact.Film.Release.liquid_total
#print axioms Kasumi.Impact.Film.Release.solid_total
#print axioms Kasumi.Impact.Film.Release.slip_total
