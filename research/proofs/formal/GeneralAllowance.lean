import GeneralDefect
/-! A posteriori enclosure of a tested thermal residual. The cell
contribution can use seventeen individual tolerances per constituent.
The sheet mismatch is accounted for separately. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Finset

variable {C E I : Type*} [MeasurableSpace E] [Fintype I] {p : Flow C E I}
  {φ : Scalar}

def Flow.allowance (p : Flow C E I) (ε : C → X → I → Bulk.Row) (c : C) (x : X) :=
  ∑ i, Bulk.radius (p.atPoint c x i).weights (ε c x i)

theorem allowances (ε : C → X → I → Bulk.Row) (c : C) (x : X)
    (h : ∀ i j, |(p.atPoint c x i).residuals j| ≤ ε c x i j) :
    |p.volumeError c x| ≤ p.allowance ε c x := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [Bulk.Point.defect_work]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

theorem weighted_bound {S : Type*} [MeasurableSpace S] {μ : Measure S} {u b ψ : S → ℝ}
    (h : ∀ᵐ s ∂μ, |u s| ≤ b s) (hi : Integrable (fun s => u s * ψ s) μ)
    (hb : Integrable (fun s => b s * |ψ s|) μ) :
    |∫ s, u s * ψ s ∂μ| ≤ ∫ s, b s * |ψ s| ∂μ := by
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae hi.abs hb
  filter_upwards [h] with s hs
  simpa only [abs_mul, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right hs (abs_nonneg (ψ s))

variable [Fintype C]

theorem tested_bound (h : Reconstruction p) (t : Test p.geo.zone φ)
    (q : FiniteHeat p φ) (v : p.geo.bulkOK φ p.volumeError)
    (s : p.geo.areaOK φ p.surfaceError) (ε : C → X → I → Bulk.Row) (β : E → ℝ)
    (bulk : ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c),
      ∀ i j, |(p.atPoint c x i).residuals j| ≤ ε c x i j)
    (face : ∀ᵐ a ∂p.geo.surface, |p.surfaceError a| ≤ β a)
    (iv : p.geo.bulkOK (fun x => |φ x|) (p.allowance ε))
    (is : p.geo.areaOK (fun x => |φ x|) β) :
    |p.imbalance φ| ≤ p.geo.body (fun x => |φ x|) (p.allowance ε) +
      p.geo.sheet (fun x => |φ x|) β := by
  rw [imbalance_identity h t q v s]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (weighted_bound (ψ := fun a => φ (p.geo.point a)) face s is))
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun c _ => weighted_bound (ψ := φ) ?_ (v c) (iv c)
  filter_upwards [bulk c] with x hx using allowances ε c x hx

end Kasumi.General
#print axioms Kasumi.General.allowances
#print axioms Kasumi.General.weighted_bound
#print axioms Kasumi.General.tested_bound
