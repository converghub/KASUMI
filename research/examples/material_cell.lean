import material_compatible

/-! A cell uses an arbitrary measure on three-dimensional material labels.
The affine observation includes the independent moment of the determinant.
No rank-one relation between the cell value and the field is required. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open MeasureTheory

structure Cell where
  μ : Measure Vec
  ρ : ℝ
  k : ℝ
  p : ℝ
  F : Mat
  j : ℝ
  v : Vec
  G : Vec → Mat
  r : Vec → ℝ
  w : Vec → Vec

def cellEnergy (c : Cell) (x : Vec) :=
  c.ρ/2 * rowPair (c.w x) (c.w x) + quartic c.k c.p (c.G x) (c.r x)

def cellBase (c : Cell) :=
  c.ρ/2 * rowPair c.v c.v + quartic c.k c.p c.F c.j

def cellPrediction (c : Cell) (x : Vec) :=
  cellBase c + c.ρ*rowPair c.v (c.w x - c.v) +
    quarticLinear c.k c.p c.F c.j (c.G x - c.F) ((c.r x)^3 - c.j^3)

def cellError (c : Cell) (x : Vec) :=
  c.ρ/2 * rowPair (c.w x - c.v) (c.w x - c.v) +
    c.k*(2*contract c.F c.F/3 - c.j^2)*contract (c.G x - c.F) (c.G x - c.F) +
    c.p*((c.r x)^3 - c.j^3)^2 / ((c.r x)^3 * c.j^6)

structure CellDomain (c : Cell) : Prop where
  density : 0 < c.ρ
  stiffness : 0 ≤ c.k
  pressure : 0 ≤ c.p
  positive : 0 < c.j
  volume : c.j^3 = jac c.F
  field : ∀ᵐ x ∂c.μ, 0 < c.r x ∧ (c.r x)^3 = jac (c.G x)
  velocity : ∀ i, AEMeasurable (fun x => c.w x i) c.μ
  gradient : ∀ i l, AEMeasurable (fun x => c.G x i l) c.μ
  root : AEMeasurable c.r c.μ

structure CellReport (c : Cell) (upper lower : ℝ) : Prop extends CellDomain c where
  energy : Integrable (cellEnergy c) c.μ
  prediction : Integrable (cellPrediction c) c.μ
  energy_le : (∫ x, cellEnergy c x ∂c.μ) ≤ upper
  prediction_ge : lower ≤ ∫ x, cellPrediction c x ∂c.μ

variable {c : Cell} {upper lower : ℝ}

theorem cell_kinetic (v w : Vec) :
    rowPair (w-v) (w-v) = rowPair w w - rowPair v v - 2*rowPair v (w-v) := by
  simp only [rowPair,Pi.sub_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cell_support (h : CellDomain c) : ∀ᵐ x ∂c.μ,
    0 ≤ cellError c x ∧ cellError c x ≤ cellEnergy c x - cellPrediction c x := by
  filter_upwards [h.field] with x hx
  obtain ⟨hr, hR⟩ := hx
  constructor
  · have hρ := h.density
    have hk := h.stiffness
    have hp := h.pressure
    have hj := h.positive
    have hs : 0 ≤ 2*contract c.F c.F/3 - c.j^2 := by
      have hd := excess_nonneg h.volume
      unfold excess at hd
      linarith only [hd,sq_nonneg c.j]
    have hv := row_positive (c.w x - c.v)
    have hm := matrix_positive (c.G x - c.F)
    unfold cellError
    positivity
  · unfold cellError cellEnergy cellPrediction cellBase
    rw [cell_kinetic]
    linarith only [quartic_support (p := c.p) h.stiffness h.positive hr h.volume hR]

theorem cell_measurable (h : CellDomain c) : AEMeasurable (cellError c) c.μ := by
  unfold cellError
  refine AEMeasurable.add (AEMeasurable.add (aemeasurable_const.mul ?_)
    (aemeasurable_const.mul ?_)) ?_
  · simp only [rowPair,Pi.sub_apply]
    refine Finset.aemeasurable_sum _ fun i _ => ?_
    exact ((h.velocity i).sub aemeasurable_const).mul ((h.velocity i).sub aemeasurable_const)
  · simp only [contract,Pi.sub_apply]
    refine Finset.aemeasurable_sum _ fun i _ => Finset.aemeasurable_sum _ fun l _ => ?_
    exact ((h.gradient i l).sub aemeasurable_const).mul
      ((h.gradient i l).sub aemeasurable_const)
  · have hr := h.root
    fun_prop

theorem cell_integrable (h : CellDomain c) (he : Integrable (cellEnergy c) c.μ)
    (hl : Integrable (cellPrediction c) c.μ) : Integrable (cellError c) c.μ := by
  apply (he.sub hl).mono' (cell_measurable h).aestronglyMeasurable
  filter_upwards [cell_support h] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2

theorem cell_bound (h : CellReport c upper lower) :
    (∫ x, cellError c x ∂c.μ) ≤ upper - lower := by
  have hi := cell_integrable h.toCellDomain h.energy h.prediction
  have hb := integral_mono_ae hi (h.energy.sub h.prediction)
    ((cell_support h.toCellDomain).mono fun _ hx => hx.2)
  simp only [Pi.sub_apply,integral_sub h.energy h.prediction] at hb
  exact hb.trans (sub_le_sub h.energy_le h.prediction_ge)

theorem cells_bound {ι : Type*} {s : Finset ι} {C : ι → Cell} {U L : ι → ℝ}
    (h : ∀ i ∈ s, CellReport (C i) (U i) (L i)) :
    (∑ i ∈ s, ∫ x, cellError (C i) x ∂(C i).μ) ≤ (∑ i ∈ s, U i) - ∑ i ∈ s, L i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i hi => cell_bound (h i hi)

/-- For a finite cell the prediction uses 3 velocity moments, 9 gradient
moments and the volume moment. The latter need not be the determinant
of the mean gradient. All moments here are unnormalised. -/
def cellObservation (c : Cell) (W : Vec) (A : Mat) (J : ℝ) :=
  let m := c.μ.real Set.univ
  m * cellBase c + c.ρ * rowPair c.v (W - m • c.v) +
    quarticLinear c.k c.p c.F c.j (A - m • c.F) (J - m*c.j^3)

def CellMoment (μ : Measure Vec) (f : Vec → ℝ) (a : ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = a

variable {μ : Measure Vec} {f g : Vec → ℝ} {a b : ℝ}

theorem cell_moment_const [IsFiniteMeasure μ] (s : ℝ) :
    CellMoment μ (fun _ => s) (μ.real Set.univ * s) :=
  ⟨integrable_const _,by rw [integral_const,smul_eq_mul]⟩

theorem cell_moment_scale (s : ℝ) (h : CellMoment μ f a) :
    CellMoment μ (fun x => s * f x) (s * a) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

theorem cell_moment_add (h : CellMoment μ f a) (q : CellMoment μ g b) :
    CellMoment μ (fun x => f x + g x) (a + b) :=
  ⟨h.1.add q.1,by rw [integral_add h.1 q.1,h.2,q.2]⟩

theorem cell_moment_sub (h : CellMoment μ f a) (q : CellMoment μ g b) :
    CellMoment μ (fun x => f x - g x) (a - b) :=
  ⟨h.1.sub q.1,by rw [integral_sub h.1 q.1,h.2,q.2]⟩

theorem cell_moment_sum {u : Axis → Vec → ℝ} {z : Vec}
    (h : ∀ i, CellMoment μ (u i) (z i)) :
    CellMoment μ (fun x => ∑ i, u i x) (∑ i, z i) := by
  have hi : ∀ i ∈ Finset.univ, Integrable (u i) μ := fun i _ => (h i).1
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi]
  exact Finset.sum_congr rfl fun i _ => (h i).2

variable {W : Vec} {A : Mat} {J : ℝ}

theorem cell_prediction [IsFiniteMeasure c.μ]
    (hw : ∀ i, CellMoment c.μ (fun x => c.w x i) (W i))
    (hG : ∀ i l, CellMoment c.μ (fun x => c.G x i l) (A i l))
    (hJ : CellMoment c.μ (fun x => (c.r x)^3) J) :
    CellMoment c.μ (cellPrediction c) (cellObservation c W A J) := by
  unfold cellPrediction cellObservation quarticLinear
  simp only [rowPair,contract,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  refine cell_moment_add (cell_moment_add (cell_moment_const _) (cell_moment_scale _ ?_))
    (cell_moment_sub (cell_moment_scale _ (cell_moment_sub
      (cell_moment_scale _ (cell_moment_scale _ ?_))
      (cell_moment_scale _ (cell_moment_sub hJ (cell_moment_const _)))))
      (cell_moment_scale _ (cell_moment_sub hJ (cell_moment_const _))))
  · exact cell_moment_sum fun i => cell_moment_scale _
      (cell_moment_sub (hw i) (cell_moment_const _))
  · exact cell_moment_sum fun i => cell_moment_sum fun l => cell_moment_scale _
      (cell_moment_sub (hG i l) (cell_moment_const _))

theorem cell_bound_from_moments [IsFiniteMeasure c.μ] (h : CellDomain c)
    (he : Integrable (cellEnergy c) c.μ)
    (hu : (∫ x, cellEnergy c x ∂c.μ) ≤ upper)
    (hw : ∀ i, CellMoment c.μ (fun x => c.w x i) (W i))
    (hG : ∀ i l, CellMoment c.μ (fun x => c.G x i l) (A i l))
    (hJ : CellMoment c.μ (fun x => (c.r x)^3) J) :
    (∫ x, cellError c x ∂c.μ) ≤ upper - cellObservation c W A J := by
  have ho := cell_prediction hw hG hJ
  exact cell_bound ⟨h, he, ho.1, hu, ho.2.ge⟩

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.cell_kinetic
#print axioms Kasumi.FreeBoundary.Material.cell_support
#print axioms Kasumi.FreeBoundary.Material.cell_measurable
#print axioms Kasumi.FreeBoundary.Material.cell_integrable
#print axioms Kasumi.FreeBoundary.Material.cell_bound
#print axioms Kasumi.FreeBoundary.Material.cells_bound
#print axioms Kasumi.FreeBoundary.Material.cell_moment_const
#print axioms Kasumi.FreeBoundary.Material.cell_moment_scale
#print axioms Kasumi.FreeBoundary.Material.cell_moment_add
#print axioms Kasumi.FreeBoundary.Material.cell_moment_sub
#print axioms Kasumi.FreeBoundary.Material.cell_moment_sum
#print axioms Kasumi.FreeBoundary.Material.cell_prediction
#print axioms Kasumi.FreeBoundary.Material.cell_bound_from_moments
