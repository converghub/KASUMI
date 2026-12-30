import ImpactTrackingLensEntropyDerivative

/-! The two layer integrals share the internal trace at height one. Subtracting its jump leaves exactly the bulk entropy production of one stream. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (tracking)
open Film (sign)
variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) {T L : ℝ}


def generatedColumn (r : Rig) (i : Bool) (t : ℝ) :=
  (Ioc (0:ℝ) 1).indicator (generated r i false t) + (Ioo (1:ℝ) 2).indicator (generated r i true t)

def entropyRate (r : Rig) (i : Bool) (t : ℝ) :=
  topRate r i t / (2+sign i) - throughSlip r i

theorem column_balance (t : ℝ) :
    (∫ y, generatedColumn r i t y) = entropyRate r i t := by
  have ha := ((generated_cont r i false t (a := 0) one_le_two).integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hb := ((generated_cont r i true t (a := 1) (le_refl 2)).integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [generatedColumn,integral_add' (ha.integrable_indicator measurableSet_Ioc)
    (hb.integrable_indicator measurableSet_Ioo),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioo,
    ←integral_Ioc_eq_integral_Ioo,generated_integral r i false t zero_le_one one_le_two,
    generated_integral r i true t one_le_two le_rfl]
  have h₀ : entropyPrimitive r i false t 0 = 0 := by
    simp [entropyPrimitive,conductive,Rail.offset,Rail.modulus]
  have ht : entropyPrimitive r i true t 2 = topRate r i t / (2+sign i) := by
    rw [entropyPrimitive,show (4:ℝ)-2=2 by norm_num]
    exact congrArg (· / (2+sign i)) (top_export r i ![t,0,2,0] rfl)
  have hs : entropyPrimitive r i true t 1 - entropyPrimitive r i false t 1 =
      throughSlip r i := by
    rw [entropyPrimitive,entropyPrimitive,←sub_div,show (4:ℝ)-1=3 by norm_num,throughSlip]
    unfold conductive
    simp only [Rail.offset,Rail.modulus,if_true,Bool.false_eq_true,if_false]
    ring
  rw [h₀,ht,entropyRate,←hs]
  ring

theorem entropy_profile (same : r.material true = r.material false) (x : X) :
    Rim.volumeEntropy i (select (Rim.stack r f c j) x) x *
      (Ioo (-2-c.R) 2).indicator (fun _ => (1:ℝ)) (x 2) =
        massTemp r j * generatedColumn r i (x 0) (x 2) := by
  simp only [Rim.stack,Rim.lower,Rail.top,select,Rail.plane_level,sub_nonpos,
    generatedColumn,Pi.add_apply,indicator_apply,mem_Ioo,mem_Ioc]
  by_cases h₀ : x 2 ≤ 0
  · have h₁ := h₀.trans zero_le_one
    simp only [h₀,not_lt.mpr h₀,not_lt.mpr h₁,false_and,if_false,if_true,add_zero,mul_zero]
    split
    · rw [Rim.liquid_volume,zero_mul]
    rw [Rim.air_volume,zero_mul]
  have hy := lt_of_not_ge h₀
  have hb : -2-c.R < x 2 := by linarith [c.radius]
  simp only [h₀,hy,hb,if_false,true_and]
  by_cases h₁ : x 2 ≤ 1
  · have h₂ := h₁.trans_lt one_lt_two
    simp only [h₁,h₂,not_lt.mpr h₁,false_and,if_false,if_true,add_zero,mul_one]
    exact layer_production _ _ _ _ same _ h₂.le
  simp only [h₁,lt_of_not_ge h₁,true_and,if_false,zero_add]
  by_cases h₂ : x 2 < 2
  · simp only [h₂,if_true,mul_one]
    exact layer_production _ _ _ _ same _ h₂.le
  simp [h₂]

theorem column_time (hT : 0 < T) :
    (∫ t in Ioo 0 T, entropyRate r i t) =
      topCurrent r i T/(2+sign i) - T * throughSlip r i := by
  have ha := (top_cont r i).integrableOn_Icc (a := 0) (b := T) (μ := volume)
  have hb : IntegrableOn (fun _ : ℝ => throughSlip r i) (Ioo 0 T) volume :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  unfold entropyRate
  rw [integral_sub ((ha.mono_set Ioo_subset_Icc_self).div_const _) hb,
    integral_div,top_integral _ _ hT,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioo,sub_zero,max_eq_left hT.le]

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.column_balance
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_profile
#print axioms Kasumi.Impact.Atlas.TrackingLens.column_time
