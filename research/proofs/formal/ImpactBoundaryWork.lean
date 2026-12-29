import ImpactBoundaryBulk
import ImpactBoundaryFront

/-! Reversible work from the fields and the strength of each jump.
No global energy residual is used to define or identify either term. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S)

def actualWork (φ : Bool → Scalar) :=
  (∫ z in w.box, Solution.compression d w φ z) + Solution.surface d w φ

def weightedWork (f : ℝ → ℝ) :=
  4 * ((∫ t in w.start..0, f t) * S.gas.a.input S.gas.d +
    (∫ t in (0:ℝ)..w.finish, f t) * thermalRate S.gas S.liquid.load +
    (∫ t in (0:ℝ)..S.arrive, f t) * S.liquid.input S.water.d +
    (∫ t in S.arrive..w.finish, f t) * (thermalRate S.water S.load + S.solid.p * S.speed)) -
    4 * Solution.weightedFront w f

def workTotal :=
  4 * (-w.start * S.gas.a.input S.gas.d +
    w.finish * thermalRate S.gas S.liquid.load +
    S.arrive * S.liquid.input S.water.d +
    (w.finish-S.arrive) * (thermalRate S.water S.load + S.solid.p * S.speed)) -
    4 * w.events

theorem actual_work_eq (h : S.Oriented) {φ : Bool → Scalar} (hp : ∀ r, ContDiff ℝ 1 (φ r)) :
    actualWork d w φ =
      if S.water.delta S.load < 0 then Release.reversibleWork d w φ
      else Film.reversibleWork d w φ := by
  unfold actualWork Solution.compression Solution.surface Solution.field
  split
  · exact (Release.work_decomposition d w φ h (by assumption) hp).2
  exact (Film.work_decomposition d w φ h (le_of_not_gt (by assumption)) hp).2

theorem ledger_actual (h : S.Oriented) :
    (Solution.ledger d w).work = actualWork d w ones := by
  rw [actual_work_eq d w h (φ := ones) (fun _ => contDiff_const),Solution.ledger]
  split <;> rfl

theorem weighted_split (f : ℝ → ℝ) :
    weightedWork w f = 4 * weightedBulk w f + 4 * weightedJumps w f := by
  rw [weightedWork,weightedBulk,weightedJumps,Solution.weightedFront,
    thermal_split,thermal_split,Fluid.work,Fluid.work]
  ring

theorem work_marginal (h : S.Oriented) {f : ℝ → ℝ} (hf : Continuous f) :
    actualWork d w (Solution.timeTest f) = weightedWork w f := by
  rw [actualWork,(bulk_marginal d w h hf).2,surface_marginal d w hf,weighted_split]

theorem work_one : weightedWork w (fun _ => 1) = workTotal w := by
  simp only [weightedWork,workTotal,Solution.weightedFront,Window.events,intervalIntegral.integral_const,
    smul_eq_mul,mul_one,zero_sub,sub_zero]

theorem ledger_work (h : S.Oriented) : (Solution.ledger d w).work = workTotal w := by
  rw [ledger_actual d w h]
  exact (work_marginal d w h (continuous_const (y := (1:ℝ)))).trans (work_one w)

/-- The transverse material parameters do not enter the pressure work. -/
theorem same_work (d' : Setup) (h : S.Oriented) {f : ℝ → ℝ} (hf : Continuous f) :
    actualWork d w (Solution.timeTest f) = actualWork d' w (Solution.timeTest f) := by
  rw [work_marginal d w h hf,work_marginal d' w h hf]

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.actual_work_eq
#print axioms Kasumi.Impact.Boundary.ledger_actual
#print axioms Kasumi.Impact.Boundary.weighted_split
#print axioms Kasumi.Impact.Boundary.work_marginal
#print axioms Kasumi.Impact.Boundary.work_one
#print axioms Kasumi.Impact.Boundary.ledger_work
#print axioms Kasumi.Impact.Boundary.same_work
