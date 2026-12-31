import ImpactDiffuseFrontShearSignal

/-!
Integration over a rectangular region of the physical shock chart. Time and lateral position
are genuinely distinct variables and the depth factor is retained.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

theorem product_three (f g h : ℝ → ℝ) :
    (∫ y : Vec, f (y 0) * (g (y 1) * h (y 2))) =
      (∫ t, f t) * ((∫ u, g u) * ∫ z, h z) := by
  have h₂ : (∫ x : Fin 2 → ℝ, g (x 0) * h (x 1)) = (∫ u, g u) * ∫ z, h z := by
    rw [←integral_prod_mul]
    exact (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp'
      (fun z => g z.1 * h z.2)
  rw [←h₂,←integral_prod_mul]
  exact (measurePreserving_piFinSuccAbove (α:=fun _ : Fin 3 => ℝ)
    (fun _ => volume) 0).integral_comp' (fun z => f z.1 * (g (z.2 0) * h (z.2 1)))

variable (t₀ t₁ a b d e : ℝ)

def box : Set Vec := Icc ![t₀,a,d] ![t₁,b,e]

theorem box_mem (y : Vec) :
    y ∈ box t₀ t₁ a b d e ↔ y 0 ∈ Icc t₀ t₁ ∧ y 1 ∈ Icc a b ∧ y 2 ∈ Icc d e := by
  constructor
  · intro h
    exact ⟨⟨h.1 0,h.2 0⟩,⟨h.1 1,h.2 1⟩,⟨h.1 2,h.2 2⟩⟩
  rintro ⟨ht,hx,hz⟩
  constructor
  · intro i
    fin_cases i
    · exact ht.1
    · exact hx.1
    exact hz.1
  intro i
  fin_cases i
  · exact ht.2
  · exact hx.2
  exact hz.2

theorem box_product (f g h : ℝ → ℝ) :
    (∫ y in box t₀ t₁ a b d e, f (y 0) * (g (y 1) * h (y 2))) =
      (∫ t in Icc t₀ t₁, f t) * ((∫ u in Icc a b, g u) * ∫ z in Icc d e, h z) := by
  rw [←integral_indicator (show MeasurableSet (box t₀ t₁ a b d e) from measurableSet_Icc),
    ←integral_indicator measurableSet_Icc,←integral_indicator measurableSet_Icc,
    ←integral_indicator measurableSet_Icc,←product_three]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [indicator,box_mem]
  split_ifs <;> simp_all

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.product_three
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.box_mem
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.box_product
