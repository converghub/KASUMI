import CoupledBulk
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scalar first variations of space-time cells. A smoothing criterion
uses volume integrals and no equation of motion. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Filter Finset
open scoped Topology

structure Test (zone : Set X) (φ : Scalar) : Prop where
  smooth : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  interior : tsupport φ ⊆ zone

namespace Test
theorem product {zone : Set X} {φ f : Scalar} (h : Test zone φ)
    (hf : ContDiff ℝ 1 f) : Test zone (fun x => f x * φ x) :=
  ⟨hf.mul h.smooth, h.compact.mul_left, tsupport_mul_subset_right.trans h.interior⟩

end Test

structure Geometry (C E : Type*) [MeasurableSpace E] where
  zone : Set X
  cell : C → Set X
  surface : Measure E
  point : E → X
  minus : E → C
  plus : E → C
  normal : E → Vec
  speed : E → ℝ

variable {C E : Type*} [MeasurableSpace E]
def Geometry.covector (g : Geometry C E) (s : E) (k : Slot) : ℝ :=
  Fin.cases (-g.speed s) (g.normal s) k

def Geometry.edge (g : Geometry C E) (k : Slot) (f : C → Scalar) (s : E) : ℝ :=
  g.covector s k * (f (g.plus s) (g.point s) - f (g.minus s) (g.point s))

variable [Fintype C]
structure Variation (g : Geometry C E) : Prop where
  finite : ∀ (k : Slot) (f : C → Scalar), (∀ c, Test g.zone (f c)) →
    Integrable (g.edge k f) g.surface
  gauss : ∀ (k : Slot) (f : C → Scalar), (∀ c, Test g.zone (f c)) →
    (∑ c, ∫ x in g.cell c, dx k (f c) x) = -∫ s, g.edge k f s ∂g.surface

structure Diffuse (g : Geometry C E) (u : ℕ → C → Scalar) : Prop where
  measurable : ∀ c, MeasurableSet (g.cell c)
  smooth : ∀ n c, ContDiff ℝ 1 (u n c)
  bounded : ∀ n c, ∀ᵐ x, ‖u n c x‖ ≤ 1
  approx : ∀ c, ∀ᵐ x, Tendsto (fun n => u n c x) atTop
    (𝓝 ((g.cell c).indicator (fun _ => (1 : ℝ)) x))
  traces : ∀ (k : Slot) (f : C → Scalar), (∀ c, Test g.zone (f c)) →
    Integrable (g.edge k f) g.surface ∧
    Tendsto (fun n => ∑ c, ∫ x, dx k (u n c) x * f c x) atTop
      (𝓝 (∫ s, g.edge k f s ∂g.surface))

variable {g : Geometry C E} {u : ℕ → C → Scalar}

theorem dx_cont {f : Scalar} (hf : ContDiff ℝ 1 f) (k : Slot) :
    Continuous (dx k f) :=
  (hf.continuous_fderiv le_rfl).clm_apply continuous_const

theorem weight_limit (d : Diffuse g u) (c : C) {f : Scalar}
    (h : Integrable f volume) :
    Tendsto (fun n => ∫ x, u n c x * f x) atTop (𝓝 (∫ x in g.cell c, f x)) := by
  rw [← integral_indicator (d.measurable c)]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ?_ h.norm ?_ ?_
  · exact fun n => (d.smooth n c).continuous.aestronglyMeasurable.mul h.aestronglyMeasurable
  · intro n
    filter_upwards [d.bounded n c] with x hx
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  · filter_upwards [d.approx c] with x hx
    by_cases hm : x ∈ g.cell c
    · simpa only [Set.indicator_of_mem hm, one_mul] using hx.mul_const (f x)
    · simpa only [Set.indicator_of_not_mem hm, zero_mul] using hx.mul_const (f x)

theorem diffuse_variation (d : Diffuse g u) : Variation g := by
  refine ⟨fun k f hf => (d.traces k f hf).1, ?_⟩
  intro k f hf
  have hi (c : C) : Integrable (dx k (f c)) volume :=
    (dx_cont (hf c).smooth k).integrable_of_hasCompactSupport
      ((hf c).compact.fderiv_apply ℝ (basis k))
  have h (n : ℕ) (c : C) :
      (∫ x, u n c x * dx k (f c) x) = -∫ x, dx k (u n c) x * f c x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := basis k)
      (f := u n c) (g := f c)
      (((dx_cont (d.smooth n c) k).mul (hf c).smooth.continuous).integrable_of_hasCompactSupport
        (hf c).compact.mul_left)
      (((d.smooth n c).continuous.mul (dx_cont (hf c).smooth k)).integrable_of_hasCompactSupport
        ((hf c).compact.fderiv_apply ℝ (basis k)).mul_left)
      (((d.smooth n c).continuous.mul (hf c).smooth.continuous).integrable_of_hasCompactSupport
        (hf c).compact.mul_left)
      ((d.smooth n c).differentiable le_rfl) ((hf c).smooth.differentiable le_rfl)
  have hlim := tendsto_finset_sum univ (fun c _ => weight_limit d c (hi c))
  simp only [h, sum_neg_distrib] at hlim
  exact tendsto_nhds_unique hlim (d.traces k f hf).2.neg

end Kasumi.General
#print axioms Kasumi.General.Test.product
#print axioms Kasumi.General.dx_cont
#print axioms Kasumi.General.weight_limit
#print axioms Kasumi.General.diffuse_variation
