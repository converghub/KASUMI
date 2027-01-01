import material_work
import material_evolution

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

open Real MeasureTheory
variable {ι : Type*} {s : Finset ι} {C : ℝ → ι → Cell}
  {U L : ℝ → ι → ℝ} {a : ℝ → ι → Vec → Vec} {g : ℝ → ℝ} {T : ℝ}

def budget (s : Finset ι) (U L : ℝ → ι → ℝ) (t : ℝ) := ∑ i ∈ s, (U t i - L t i)
def totalError (s : Finset ι) (C : ℝ → ι → Cell) (t : ℝ) :=
  ∑ i ∈ s, ∫ x, cellError (C t i) x ∂(C t i).μ

theorem observable (h : ∀ i ∈ s, CellReport (C T i) (U T i) (L T i)) :
    0 ≤ totalError s C T ∧ totalError s C T ≤ budget s U L T := by
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    exact integral_nonneg_of_ae ((cell_support (h i hi).toCellDomain).mono fun _ he => he.1)
  · unfold budget totalError
    rw [Finset.sum_sub_distrib]
    exact cells_bound h

/-- The rate assumption is a work inequality for the total reported
budget. All stress, flux and boundary terms must be accounted for before
using it. Individual cells need not satisfy separate rate inequalities. -/
theorem propagated (ht : 0 ≤ T) (hg : Continuous g)
    (hc : ∀ t ∈ Icc 0 T, ∀ i ∈ s, CellReport (C t i) (U t i) (L t i))
    (hw : ∀ t ∈ Icc 0 T, ∀ i ∈ s, Integrable (workRate (C t i) (a t i)) (C t i).μ)
    (ha : ∀ t ∈ Icc 0 T, ∀ i ∈ s, Integrable (costRate (C t i) (a t i)) (C t i).μ)
    (hu : ∀ t ∈ Icc 0 T, 0 ≤ g t ∧
      (∑ i ∈ s, ∫ x, costRate (C t i) (a t i) x ∂(C t i).μ) ≤ (g t)^2)
    (hd : ∀ t ∈ Icc 0 T, ∃ d, HasDerivAt (budget s U L) d t ∧
      d ≤ ∑ i ∈ s, ∫ x, workRate (C t i) (a t i) x ∂(C t i).μ) :
    √(2*totalError s C T) ≤ √(2*budget s U L 0) + ∫ t in (0:ℝ)..T, g t := by
  have hr := (observable (hc T (right_mem_Icc.mpr ht))).2
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))).trans
    (growth ht hg ?_)
  intro t hx
  have hb := observable (hc t hx)
  have hp := hb.1.trans hb.2
  obtain ⟨d,he,hw'⟩ := hd t hx
  exact ⟨hp,(hu t hx).1,d,_,he,hw',(power_sq (hc t hx) (hw t hx) (ha t hx)).trans
    (mul_le_mul_of_nonneg_left (hu t hx).2 (mul_nonneg (by norm_num) hp))⟩

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.observable
#print axioms Kasumi.FreeBoundary.Material.propagated
