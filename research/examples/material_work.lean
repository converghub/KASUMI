import material_cell
import Mathlib.Algebra.QuadraticDiscriminant

/-! The velocity contribution to the reported energy gap controls the
work of an acceleration error. The two scalar multipliers are shared by
all cells, so the final square estimate includes signed cancellations. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open MeasureTheory

def workRate (c : Cell) (a : Vec → Vec) (x : Vec) :=
  c.ρ * rowPair (c.w x - c.v) (a x)

def costRate (c : Cell) (a : Vec → Vec) (x : Vec) :=
  c.ρ * rowPair (a x) (a x)

theorem work_square (u v : Vec) (A B : ℝ) :
    2*A*B*rowPair u v ≤ A^2*rowPair u u + B^2*rowPair v v := by
  have h := row_positive (A • u - B • v)
  simp only [rowPair,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three] at h ⊢
  linarith only [h]

theorem work_pointwise {c : Cell} (h : CellDomain c) (a : Vec → Vec) (A B : ℝ) :
    ∀ᵐ x ∂c.μ, 2*A*B*workRate c a x ≤ 2*A^2*cellError c x + B^2*costRate c a x := by
  filter_upwards [h.field] with x hx
  have hs : 0 ≤ 2*contract c.F c.F/3 - c.j^2 := by
    have hd := excess_nonneg h.volume
    unfold excess at hd
    linarith only [hd,sq_nonneg c.j]
  have hk := h.stiffness
  have hp := h.pressure
  have hj := h.positive
  have hr := hx.1
  have hm := matrix_positive (c.G x - c.F)
  have he : c.ρ/2*rowPair (c.w x - c.v) (c.w x - c.v) ≤ cellError c x := by
    unfold cellError
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  unfold workRate costRate
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg A),
    mul_le_mul_of_nonneg_left (work_square (c.w x - c.v) (a x) A B) h.density.le]

theorem power_bound {c : Cell} {U L : ℝ} {a : Vec → Vec} (h : CellReport c U L)
    (hw : Integrable (workRate c a) c.μ) (ha : Integrable (costRate c a) c.μ) (A B : ℝ) :
    2*A*B*(∫ x, workRate c a x ∂c.μ) ≤ 2*A^2*(U-L) + B^2*(∫ x, costRate c a x ∂c.μ) := by
  have hi := cell_integrable h.toCellDomain h.energy h.prediction
  have hb := integral_mono_ae (hw.const_mul (2*A*B))
    ((hi.const_mul (2*A^2)).add (ha.const_mul (B^2))) (work_pointwise h.toCellDomain a A B)
  simp only [Pi.add_apply,integral_add (hi.const_mul (2*A^2)) (ha.const_mul (B^2)),
    integral_const_mul] at hb
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left (cell_bound h)
    (by positivity : 0 ≤ 2*A^2)) le_rfl)

variable {ι : Type*} {s : Finset ι} {C : ι → Cell} {U L : ι → ℝ} {a : ι → Vec → Vec}

theorem work_bound (h : ∀ i ∈ s, CellReport (C i) (U i) (L i))
    (hw : ∀ i ∈ s, Integrable (workRate (C i) (a i)) (C i).μ)
    (ha : ∀ i ∈ s, Integrable (costRate (C i) (a i)) (C i).μ) (A B : ℝ) :
    2*A*B*(∑ i ∈ s, ∫ x, workRate (C i) (a i) x ∂(C i).μ) ≤
      2*A^2*(∑ i ∈ s, (U i - L i)) + B^2*(∑ i ∈ s, ∫ x, costRate (C i) (a i) x ∂(C i).μ) := by
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => power_bound (h i hi) (hw i hi) (ha i hi) A B

theorem power_sq (h : ∀ i ∈ s, CellReport (C i) (U i) (L i))
    (hw : ∀ i ∈ s, Integrable (workRate (C i) (a i)) (C i).μ)
    (ha : ∀ i ∈ s, Integrable (costRate (C i) (a i)) (C i).μ) :
    (∑ i ∈ s, ∫ x, workRate (C i) (a i) x ∂(C i).μ)^2 ≤
      2*(∑ i ∈ s, (U i - L i))*(∑ i ∈ s, ∫ x, costRate (C i) (a i) x ∂(C i).μ) := by
  let W := ∑ i ∈ s, ∫ x, workRate (C i) (a i) x ∂(C i).μ
  let E := ∑ i ∈ s, (U i - L i)
  let K := ∑ i ∈ s, ∫ x, costRate (C i) (a i) x ∂(C i).μ
  have d : discrim (2*E) (-2*W) K ≤ 0 := by
    apply discrim_le_zero
    intro x
    have m : 2*x*1*W ≤ 2*x^2*E + 1^2*K := work_bound h hw ha x 1
    linarith only [m]
  change W^2 ≤ 2*E*K
  unfold discrim at d
  linarith only [d]

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.work_square
#print axioms Kasumi.FreeBoundary.Material.work_pointwise
#print axioms Kasumi.FreeBoundary.Material.power_bound
#print axioms Kasumi.FreeBoundary.Material.work_bound
#print axioms Kasumi.FreeBoundary.Material.power_sq
