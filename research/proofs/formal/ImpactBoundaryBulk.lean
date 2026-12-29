import ImpactBoundaryFan

/-! Reduction of the actual reversible volume integral to the two
fan wedges, with continuous weights. Integrability is proved before
using additivity, including the singularity at each fan vertex. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem compression_rows (h : S.Oriented) {ψ : Scalar} (hp : Continuous ψ) :
    IntegrableOn (fun z => ψ z * reversible (Solution.field d w b i z) z) w.box volume ∧
    (∫ z in w.box, ψ z * reversible (Solution.field d w b i z) z) =
      Solution.rowSum d w b i (fun a e R => R.compression a e ψ) := by
  refine Solution.stream_integral d w b i (g := fun B z => ψ z * reversible B z) h ?_ ?_ ?_
  · intro a e l r B p
    have hi : IntegrableOn (reversible B) (region a e l r) volume := by
      simpa only [one_mul] using
        (p.integrable .caloric (contDiff_const (c := (1:ℝ)))).2
    exact IntegrableOn.continuousOn_mul hp.continuousOn hi (region_compact p.ordered)
  · intro a e l r B _ _ hw
    simp only [hw,mul_zero]
    exact integrable_zero _ _ _
  intro hn
  rw [Release.fanRegion,(Release.positions hn).1,(Release.positions hn).2]
  have hj := Release.work_integrable d S.water.post S.water.v S.depth S.arrive b i
    (S.water.range S.load) hn (contDiff_const (c := (1:ℝ))) w.finish
  simp only [one_mul] at hj
  exact IntegrableOn.continuousOn_mul hp.continuousOn hj
    (region_compact (Release.widening _ _ _ _ (S.water.range S.load) hn))

theorem wet_zero (A : Fluid) (u : ℝ) (a e : ℝ) (l r : Line) (ψ : Scalar) :
    (Row.cell l r (wet d A u b i)).compression a e ψ = 0 :=
  cell_zero _ (wet_work d A u b i) _ _ _ _ _

theorem plate_zero (A : Solid.Material) (u : ℝ) (a e : ℝ) (l r : Line) (ψ : Scalar) :
    (Row.cell l r (plate d A u b)).compression a e ψ = 0 :=
  cell_zero _ (plate_work d A u b) _ _ _ _ _

theorem initial_zero (ψ : Scalar) :
    (initialGas w).compression w.start 0 ψ = 0 := by
  rw [initialGas,join_compression,Stack.incident,Stack.air,
    cell_zero _ (S.gas.before_layer S.gasSignal 0 0 S.gas_signal).work,
    cell_zero _ (S.gas.incoming_layer S.f 0 0 S.smooth_f).work,add_zero]

theorem return_zero (S : Stack) (a e : ℝ) (ψ : Scalar) :
    (sheet d b i (returnFlow S)).compression a e ψ = 0 := by
  rw [returnFlow]
  split <;> simp only [sheet,join_compression,wet_zero,add_zero]

theorem stream_reduction (ψ : Scalar) :
    Solution.rowSum d w b i (fun a e R => R.compression a e ψ) =
      w.gas.compression 0 S.arrive ψ + w.gas.compression S.arrive w.finish ψ +
      if S.water.delta S.load < 0 then
        (Release.cell d S b i).compression S.arrive w.finish ψ else 0 := by
  rw [Solution.rowSum,Solution.lastRow]
  split <;>
    simp only [waiting,crossing,coupled,support,travel,moving,Release.after,Release.upstream,
      Release.downstream,sheet,join_compression,wet_zero,plate_zero,return_zero,initial_zero,
      add_zero,zero_add,add_assoc]

theorem gas_reduction (a e : ℝ) (ψ : Scalar) :
    w.gas.compression a e ψ =
      if S.gas.delta S.liquid.load < 0 then
        bulk a e (Release.left S.gas.post S.gas.v 0 0)
          (Release.right S.gas.post S.gas.v 0 0 (S.gas.delta S.liquid.load))
          (fun z => ψ z * reversible (Fan.Shear.body S.gas.post S.gas.v S.gasSignal 0 0) z)
      else 0 := by
  have hb := (S.gas.before_layer S.gasSignal 0 0 S.gas_signal).work
  have hc := (S.gas.after_layer S.liquid.load S.gasSignal 0 0 S.gas_signal).work
  rw [Window.gas,Incident.track]
  split
  · rename_i hh
    rw [cell_zero _ hb,if_neg (not_lt.mpr hh.ge)]
  rw [Incident.packet,join_compression,join_compression,cell_zero _ hb,cell_zero _ hc,
    zero_add,add_zero,Incident.middle]
  split
  · rename_i hn
    rw [S.gas.rear_fan _ hn,Incident.tip,if_pos hn]
    rfl
  exact cell_zero _ hb _ _ _ _ _

def weightedBulk (f : ℝ → ℝ) :=
  (∫ t in (0:ℝ)..w.finish, f t) * fanRate S.gas S.liquid.load +
  (∫ t in S.arrive..w.finish, f t) * fanRate S.water S.load

theorem stream_bulk (h : S.Oriented) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun z => f (z 0) * reversible (Solution.field d w b i z) z) w.box volume ∧
    (∫ z in w.box, f (z 0) * reversible (Solution.field d w b i z) z) = weightedBulk w f := by
  obtain ⟨hi,he⟩ := compression_rows d w b i h (ψ := fun z => f (z 0))
    (hf.comp (continuous_apply 0))
  refine ⟨hi,he.trans ?_⟩
  have hg {a e : ℝ} (ha : 0 ≤ a) (he : a ≤ e) :=
    gas_compression 0 0 S.gas S.liquid.load S.gasSignal S.gas_signal
      (still w.left) (path 0 0 S.water.v) ha he f
  rw [stream_reduction,Window.gas,hg le_rfl S.time_pos.le,hg S.time_pos.le w.late.le,
    ←add_mul,intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),weightedBulk]
  split
  · exact congrArg (_ + ·) (liquid_compression d w b i (by assumption) f)
  rename_i hn
  rw [show fanRate S.water S.load = 0 from if_neg hn,mul_zero]

theorem bulk_marginal (h : S.Oriented) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (Solution.compression d w (Solution.timeTest f)) w.box volume ∧
    (∫ z in w.box, Solution.compression d w (Solution.timeTest f) z) = 4 * weightedBulk w f := by
  obtain ⟨hi,he⟩ := Release.Second.four_integral w
    (fun r k z => f (z 0) * reversible (Solution.field d w r k z) z)
    (fun r k => (stream_bulk d w r k h hf).1)
  refine ⟨hi,he.trans ?_⟩
  simp only [four,both,fun r k => (stream_bulk d w r k h hf).2]
  ring

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.compression_rows
#print axioms Kasumi.Impact.Boundary.wet_zero
#print axioms Kasumi.Impact.Boundary.plate_zero
#print axioms Kasumi.Impact.Boundary.initial_zero
#print axioms Kasumi.Impact.Boundary.return_zero
#print axioms Kasumi.Impact.Boundary.stream_reduction
#print axioms Kasumi.Impact.Boundary.gas_reduction
#print axioms Kasumi.Impact.Boundary.stream_bulk
#print axioms Kasumi.Impact.Boundary.bulk_marginal
