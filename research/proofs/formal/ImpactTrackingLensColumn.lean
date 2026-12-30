import ImpactTrackingLensAxial

/-! Factoring the axial coordinate on the four transverse faces and on the slip sheet. The two traces have length L each. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) (j : Bool)
variable {T L a b : ℝ}


def downstream (x : ℝ) : Bool := if x ≤ 0 then false else true

theorem split_middle (F : ℝ → ℝ) (G : ℝ × ℝ → ℝ) :
    (∫ x : Vec, F (x 1) * G (x 0,x 2)) =
      (∫ w, F w) * ∫ p, G p ∂(volume.prod volume) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Axis => ℝ) 1
  let k := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have h : MeasurePreserving e :=
    measurePreserving_piFinSuccAbove (fun _ : Axis => (volume : Measure ℝ)) 1
  have hk : MeasurePreserving k :=
    measurePreserving_piFinTwo (fun _ => (volume : Measure ℝ))
  rw [← Measure.volume_eq_prod,← hk.integral_comp',← integral_prod_mul,
    ← Measure.volume_eq_prod,← h.integral_comp']
  rfl

theorem half_mass (hL : 0 < L) (D : Bool → ℝ) :
    (∫ u, (Ioo (-L) L).indicator (fun x => D (downstream x)) u) = L*(D false + D true) := by
  let a := (Ioc (-L) 0).indicator (fun _ => D false)
  let b := (Ioo 0 L).indicator (fun _ => D true)
  have ha : Integrable a volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
  have hb : Integrable b volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioo_lt_top))
  have he : (Ioo (-L) L).indicator (fun x => D (downstream x)) = a + b := by
    funext x
    simp only [a,b,indicator_apply,mem_Ioo,mem_Ioc,Pi.add_apply,downstream]
    by_cases h : x ≤ 0
    · simp [h,h.trans_lt hL,not_lt.mpr h]
    have h' := lt_of_not_ge h
    simp [h,h',show -L < x by linarith]
  rw [he,integral_add' ha hb]
  simp [a,b,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioo,
    setIntegral_const,Real.volume_real_Ioc,Real.volume_real_Ioo,max_eq_left hL.le]
  ring

def column (T L : ℝ) (B : Set ℝ) : Set Vec :=
  {y | y 0 ∈ Ioo 0 T ∧ y 1 ∈ Ioo (-L) L ∧ y 2 ∈ B}

theorem column_integral (hL : 0 < L) (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (D : Bool → ℝ) (F : ℝ × ℝ → ℝ) {H : Vec → ℝ}
    (h : ∀ x ∈ column T L B, H x = D (downstream (x 1)) * F (x 0,x 2)) :
    (∫ x, (column T L B).indicator H x) =
      L*(D false + D true) * ∫ p in Ioo 0 T ×ˢ B, F p ∂(volume.prod volume) := by
  have he (x : Vec) :
      (column T L B).indicator H x =
        (Ioo (-L) L).indicator (fun u => D (downstream u)) (x 1) *
          (Ioo 0 T ×ˢ B).indicator F (x 0,x 2) := by
    by_cases h₁ : x ∈ column T L B
    · rw [indicator_of_mem h₁,indicator_of_mem h₁.2.1,
        indicator_of_mem (show (x 0,x 2) ∈ Ioo 0 T ×ˢ B from ⟨h₁.1,h₁.2.2⟩),h x h₁]
    rw [indicator_of_not_mem h₁]
    by_cases hx : x 1 ∈ Ioo (-L) L
    · rw [indicator_of_not_mem (show (x 0,x 2) ∉ Ioo 0 T ×ˢ B from
        fun he => h₁ ⟨he.1,hx,he.2⟩),mul_zero]
    rw [indicator_of_not_mem hx,zero_mul]
  simp_rw [he]
  rw [split_middle,half_mass hL,integral_indicator (measurableSet_Ioo.prod hB)]

theorem flat_column (hL : 0 < L) (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (D : Bool → ℝ) (F : ℝ → ℝ) {H : Vec → ℝ}
    (h : ∀ x ∈ column T L B, H x = D (downstream (x 1)) * F (x 0)) :
    (∫ x, (column T L B).indicator H x) =
      L*(D false + D true) * ((∫ t in Ioo 0 T, F t) * volume.real B) := by
  rw [column_integral hL T B hB D (fun p => F p.1) h,← Measure.prod_restrict]
  have he := integral_prod_mul (μ := volume.restrict (Ioo 0 T)) (ν := volume.restrict B)
    F (fun _ => (1:ℝ))
  simp only [mul_one,setIntegral_const,smul_eq_mul] at he
  rw [he]

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.split_middle
#print axioms Kasumi.Impact.Atlas.TrackingLens.half_mass
#print axioms Kasumi.Impact.Atlas.TrackingLens.column_integral
#print axioms Kasumi.Impact.Atlas.TrackingLens.flat_column
