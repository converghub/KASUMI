import ImpactMovingLaw
import ImpactMovingAccount

/-! The representation on the conservation rows. A momentum residual
picks up a mass residual. An energy residual mixes with the mass and
three momentum rows. Each strain row mixes with its material column. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Finset
open Flow (Qty)

def mix (c : Vec) (q : Qty) (u : Qty → ℝ) : ℝ :=
  match q with
  | .mass => u .mass
  | .impulse j => u (.impulse j) + c j * u .mass
  | .energy => u .energy + dot c c / 2 * u .mass + ∑ j, c j * u (.impulse j)
  | .column k => u (.column k)
  | .strain j k => u (.strain j k) - c j * u (.column k)
  | .caloric => u .caloric

variable (c : Vec) (q : Qty)

theorem mix_zero : mix c q (fun _ => 0) = 0 := by
  cases q <;> simp [mix]

theorem mix_add (u v : Qty → ℝ) :
    mix c q (fun r => u r + v r) = mix c q u + mix c q v := by
  cases q <;> simp only [mix,mul_add,sum_add_distrib] <;> ring

theorem mix_mul (u : Qty → ℝ) (a : ℝ) :
    mix c q (fun r => u r * a) = mix c q u * a := by
  cases q <;> simp only [mix,add_mul,sub_mul,sum_mul,mul_assoc]

theorem mix_sum {ι : Type} (s : Finset ι) (u : Qty → ι → ℝ) :
    mix c q (fun r => ∑ j ∈ s, u r j) = ∑ j ∈ s, mix c q (fun r => u r j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,mix_zero]
  | @insert a s ha ih =>
    simp only [sum_insert ha,mix_add,ih]

theorem nice_mix {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {u : Qty → Y → ℝ} (h : ∀ r, Nice (u r)) :
    Nice (fun y => mix c q (fun r => u r y)) := by
  have hs (a : ℝ) (r : Qty) : Nice (fun y => a * u r y) :=
    (nice (continuous_const (y := a))).mul (h r)
  cases q with
  | mass => exact h .mass
  | impulse j => exact (h (.impulse j)).add (hs (c j) .mass)
  | energy =>
    exact ((h .energy).add (hs (dot c c / 2) .mass)).add
      (nice_sum (f := fun j y => c j * u (.impulse j) y) fun j => hs (c j) (.impulse j))
  | column k => exact h (.column k)
  | strain j k => exact nice_sub (h (.strain j k)) (hs (c j) (.column k))
  | caloric => exact h .caloric

theorem integral_mix {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {u : Qty → Y → ℝ} (h : ∀ r, Integrable (u r) μ) :
    (∫ y, mix c q (fun r => u r y) ∂μ) = mix c q (fun r => ∫ y, u r y ∂μ) := by
  cases q with
  | mass | column | caloric => rfl
  | impulse j =>
    simp only [mix]
    rw [integral_add (h (.impulse j)) ((h .mass).const_mul (c j)),integral_const_mul]
  | energy =>
    have hs (j : Axis) (_ : j ∈ univ) : Integrable (fun y => c j * u (.impulse j) y) μ :=
      (h (.impulse j)).const_mul (c j)
    have hm := (h .mass).const_mul (dot c c / 2)
    simp only [mix]
    erw [integral_add ((h .energy).add hm) (integrable_finset_sum _ hs),
      integral_add (h .energy) hm,integral_finset_sum _ hs]
    simp only [integral_const_mul]
  | strain j k =>
    simp only [mix]
    rw [integral_sub (h (.strain j k)) ((h (.column k)).const_mul (c j)),integral_const_mul]

theorem work_mix (C : Qty → Current) (φ : Scalar) (x : X) :
    Wedge.work φ (fun k y => mix c q (fun r => C r k y)) x =
      mix c q (fun r => Wedge.work φ (C r) x) := by
  simp only [Wedge.work,mix_sum,mix_mul]

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.mix_zero
#print axioms Kasumi.Impact.Atlas.Boost.mix_add
#print axioms Kasumi.Impact.Atlas.Boost.mix_mul
#print axioms Kasumi.Impact.Atlas.Boost.mix_sum
#print axioms Kasumi.Impact.Atlas.Boost.nice_mix
#print axioms Kasumi.Impact.Atlas.Boost.integral_mix
#print axioms Kasumi.Impact.Atlas.Boost.work_mix
