import ImpactTracerIntegral

/-! No mass crosses either transverse strip face. The two remaining
transverse faces cancel for any periodic test, including tests
vanishing there. No matching of tests across the lip is needed. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def EndPeriodic (ψ : Scalar) := ∀ t x y : ℝ, ψ ![t,x,y,1] = ψ ![t,x,y,0]

def ParallelMass : Row → Prop
  | .cell _ _ B => (∀ z, B.v z 1 = 0) ∧ EndPeriodic (mass B 3)
  | .join L R _ _ => ParallelMass L ∧ ParallelMass R

variable {R : Row} {ψ : Scalar}

theorem parallel_point (h : ParallelMass R) (z : X) : mass (R.atPoint z) 2 z = 0 := by
  induction R with
  | cell l r B =>
    change B.ρ z * B.v z 1 = 0
    rw [h.1,mul_zero]
  | join L R c q hl hr =>
    rw [Row.atPoint]
    split
    · exact hl h.1
    exact hr h.2

theorem mass_walls (a e : ℝ) (l r : Line) (B : Body)
    (h : ParallelMass (.cell l r B)) (hp : EndPeriodic ψ) :
    walls a e l r (test ψ (mass B)) = 0 := by
  have hy (v : ℝ) : side a e l r (test ψ (mass B)) 2 v = 0 := by
    have he (z : X) : mass B 2 z = 0 := parallel_point h z
    simp [side,test,he]
  have hz : side a e l r (test ψ (mass B)) 3 1 = side a e l r (test ψ (mass B)) 3 0 := by
    apply integral_congr_ae
    filter_upwards with y
    let p := Wedge.chart l r ((3 : Slot).insertNth 0 y)
    exact congrArg (width l r (y 0) * ·)
      (congrArg₂ (· * ·) (hp (p 0) (p 1) (p 2)) (h.2 (p 0) (p 1) (p 2)))
  rw [walls,hy,hy,hz,sub_self,sub_self,add_zero]

theorem parallel_side (a e : ℝ) (h : ParallelMass R) (hp : EndPeriodic ψ) :
    R.side a e .density ψ = 0 := by
  induction R with
  | cell l r B => exact mass_walls a e l r B h hp
  | join L R c q hl hr =>
    change L.side a e .density ψ + R.side a e .density ψ = _
    rw [hl h.1,hr h.2,add_zero]

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem parallel_initial : ParallelMass (initialGas w) :=
  ⟨⟨fun _ => rfl,fun _ _ _ => rfl⟩,⟨fun _ => rfl,fun _ _ _ => rfl⟩⟩

theorem parallel_gas : ParallelMass w.gas := by
  unfold Window.gas Incident.track
  split
  · exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  refine ⟨⟨⟨fun _ => rfl,fun _ _ _ => rfl⟩,?_⟩,⟨fun _ => rfl,fun _ _ _ => rfl⟩⟩
  unfold Incident.middle
  split <;> exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩

theorem parallel_support : ParallelMass (sheet d b i (support w)) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

theorem parallel_moving : ParallelMass (sheet d b i (moving w)) :=
  ⟨⟨fun _ => rfl,fun _ _ _ => rfl⟩,⟨fun _ => rfl,fun _ _ _ => rfl⟩⟩

theorem parallel_waiting : ParallelMass (sheet d b i (waiting w)) :=
  ⟨parallel_initial w,⟨⟨fun _ => rfl,fun _ _ _ => rfl⟩,parallel_support d w b i⟩⟩

theorem parallel_crossing : ParallelMass (sheet d b i (crossing w)) :=
  ⟨⟨parallel_gas w,⟨⟨fun _ => rfl,fun _ _ _ => rfl⟩,⟨fun _ => rfl,fun _ _ _ => rfl⟩⟩⟩,
    parallel_support d w b i⟩

theorem parallel_last : ParallelMass (lastRow d w b i) := by
  rw [lastRow]
  split
  · exact ⟨⟨⟨parallel_gas w,⟨fun _ => rfl,fun _ _ _ => rfl⟩⟩,
      ⟨fun _ => rfl,fun _ _ _ => rfl⟩⟩,
      ⟨⟨fun _ => rfl,fun _ _ _ => rfl⟩,parallel_moving d w b i⟩⟩
  refine ⟨⟨parallel_gas w,?_⟩,parallel_moving d w b i⟩
  rw [returnFlow]
  split
  · exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  exact ⟨⟨fun _ => rfl,fun _ _ _ => rfl⟩,⟨fun _ => rfl,fun _ _ _ => rfl⟩⟩

theorem stream_parallel (z : X) : mass (field d w b i z) 2 z = 0 := by
  have he : field d w b i z = if z 0 ≤ S.arrive then
      if z 0 ≤ 0 then (sheet d b i (waiting w)).atPoint z else (sheet d b i (crossing w)).atPoint z
      else (lastRow d w b i).atPoint z := by
    unfold field lastRow
    split <;> rfl
  rw [he]
  split
  · split
    · exact parallel_point (parallel_waiting d w b i) z
    exact parallel_point (parallel_crossing d w b i) z
  exact parallel_point (parallel_last d w b i) z

theorem material_parallel (m : Matter) (z : X) : materialMass d w b i m 2 z = 0 := by
  simp [materialMass,stream_parallel]

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.parallel_point
#print axioms Kasumi.Impact.Solution.mass_walls
#print axioms Kasumi.Impact.Solution.parallel_side
#print axioms Kasumi.Impact.Solution.parallel_initial
#print axioms Kasumi.Impact.Solution.parallel_gas
#print axioms Kasumi.Impact.Solution.parallel_support
#print axioms Kasumi.Impact.Solution.parallel_moving
#print axioms Kasumi.Impact.Solution.parallel_waiting
#print axioms Kasumi.Impact.Solution.parallel_crossing
#print axioms Kasumi.Impact.Solution.parallel_last
#print axioms Kasumi.Impact.Solution.stream_parallel
#print axioms Kasumi.Impact.Solution.material_parallel
