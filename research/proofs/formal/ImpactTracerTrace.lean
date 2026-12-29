import ImpactTracerWall

/-! The only longitudinal inflow is post-shock gas at the fixed
left face. The moving material contacts are impermeable separately.
After cancellation, the temporal data of the liquid are the total
section less the two other materials. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable {R : Row} {ψ : Scalar}

theorem tied_face (a e : ℝ) (B : Body) (l : Line) (ψ : Scalar)
    (hv : ∀ z, B.v z 0 = l.s) : face a e l (test ψ (mass B)) = 0 := by
  simp only [face,through_test,mass_flux,hv,sub_self,mul_zero,integral_zero]

theorem tied_outward (a e : ℝ) (ht : ParallelMass R) (hp : EndPeriodic ψ)
    (hl : ∀ z, R.first.v z 0 = R.west.s) (hr : ∀ z, R.last.v z 0 = R.east.s) :
    R.outward a e .density ψ = 0 := by
  rw [Row.outward,parallel_side a e ht hp,Row.right,Row.left]
  simp only [Channel.flow,tied_face a e R.first _ ψ hl,tied_face a e R.last _ ψ hr,
    sub_zero,add_zero]

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def inflowMass (a e : ℝ) (ψ : Scalar) :=
  span a e (still w.left) ψ * (S.gas.post.ρ * S.gas.v)

theorem inflow_outward (a e : ℝ) (ht : ParallelMass R) (hp : EndPeriodic ψ)
    (hl : R.west = still w.left) (hi : R.first = S.incident)
    (hr : ∀ z, R.last.v z 0 = R.east.s) :
    R.outward a e .density ψ = -inflowMass w a e ψ := by
  have hv (z : X) : through (mass S.incident) (still w.left).s z = S.gas.post.ρ * S.gas.v := by
    rw [mass_flux]
    exact congrArg (S.gas.post.ρ * ·) (sub_zero S.gas.v)
  rw [Row.outward,parallel_side a e ht hp,Row.right,Row.left,hl,hi]
  simp only [Channel.flow,tied_face a e R.last _ ψ hr,zero_sub,add_zero]
  simp only [face,through_test,hv,integral_mul_const,inflowMass,span]

theorem inflow_add {a t e : ℝ} (ha : a ≤ t) (he : t ≤ e) (hp : Continuous ψ) :
    inflowMass w a e ψ = inflowMass w a t ψ + inflowMass w t e ψ := by
  rw [inflowMass,inflowMass,inflowMass,span_add ha he _ hp,add_mul]

theorem gas_trace (hp : Continuous ψ) (hz : EndPeriodic ψ) :
    gasTrace w ψ = w.gas.sectionAt .density ψ w.finish -
      (initialGas w).sectionAt .density ψ w.start - inflowMass w w.start w.finish ψ := by
  have h₀ := inflow_outward w w.start 0 (parallel_initial w) hz rfl rfl (fun _ => rfl)
  have h₁ := inflow_outward w 0 w.finish (parallel_gas w) hz w.gas_ends.1 w.gas_ends.2.2.1
    (by rw [w.gas_ends.2.2.2,w.gas_ends.2.1]; exact fun _ => (S.gas.transmit_v S.liquid).symm)
  have he : (initialGas w).sectionAt .density ψ 0 = w.gas.sectionAt .density ψ 0 := by
    rw [w.gas_at_zero]
    simp only [initialGas,Row.sectionAt,Row.volume,path_start,still_pos,slice_zero,add_zero]
  rw [gasTrace,massTrace,massTrace,h₀,h₁,he,
    inflow_add w w.early.le (S.time_pos.trans w.late).le hp]
  ring

theorem solid_trace (hz : EndPeriodic ψ) :
    solidTrace d w b i ψ = (sheet d b i (moving w)).sectionAt .density ψ w.finish -
      (sheet d b i (support w)).sectionAt .density ψ w.start := by
  have h₀ := tied_outward w.start S.arrive (parallel_support d w b i) hz
    (fun _ => rfl) (fun _ => rfl)
  have h₁ := tied_outward S.arrive w.finish (parallel_moving d w b i) hz
    (fun _ => rfl) (fun _ => rfl)
  have he : (sheet d b i (support w)).sectionAt .density ψ S.arrive =
      (sheet d b i (moving w)).sectionAt .density ψ S.arrive := by
    simp only [support,moving,sheet,Row.sectionAt,Row.volume,aligned,still_pos,path_start,
      slice_zero,zero_add]
  rw [solidTrace,massTrace,massTrace,h₀,h₁,he]
  ring

theorem stream_trace (hp : Continuous ψ) (hz : EndPeriodic ψ) :
    streamTrace d w b i ψ = (lastRow d w b i).sectionAt .density ψ w.finish -
      (sheet d b i (waiting w)).sectionAt .density ψ w.start - inflowMass w w.start w.finish ψ := by
  have h₀ := inflow_outward w w.start 0 (parallel_waiting d w b i) hz rfl rfl (fun _ => rfl)
  have h₁ := inflow_outward w 0 S.arrive (parallel_crossing d w b i) hz
    w.gas_ends.1 w.gas_ends.2.2.1 (fun _ => rfl)
  have h₂ := inflow_outward w S.arrive w.finish (parallel_last d w b i) hz
    (last_ends d w b i).1 (by rw [lastRow]; split <;> exact w.gas_ends.2.2.1)
    (by rw [lastRow]; split <;> exact fun _ => rfl)
  rw [streamTrace,rowSum,h₀,h₁,h₂,inflow_add w w.early.le (S.time_pos.trans w.late).le hp,
    inflow_add w S.time_pos.le w.late.le hp]
  ring

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.tied_face
#print axioms Kasumi.Impact.Solution.tied_outward
#print axioms Kasumi.Impact.Solution.inflow_outward
#print axioms Kasumi.Impact.Solution.inflow_add
#print axioms Kasumi.Impact.Solution.gas_trace
#print axioms Kasumi.Impact.Solution.solid_trace
#print axioms Kasumi.Impact.Solution.stream_trace
