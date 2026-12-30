import ImpactTrackingLensSection

/-! Disjoint half-cells cut at the front. The upstream cell owns the common plane. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.ArcProfile (lowerY strip under above)
variable (c : Arc) {T L : ℝ}


theorem triplet (F : ℝ → ℝ × ℝ → ℝ) :
    (∫ x : Vec, F (x 0) (x 2,x 1)) =
      ∫ p, F p.1 p.2 ∂(volume.prod (volume.prod volume)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Axis => ℝ) 0
  let k := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have h : MeasurePreserving e :=
    measurePreserving_piFinSuccAbove (fun _ : Axis => (volume : Measure ℝ)) 0
  have hk : MeasurePreserving k :=
    measurePreserving_piFinTwo (fun _ => (volume : Measure ℝ))
  have hs : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have hv : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) := by
    simpa only [Measure.volume_eq_prod] using hs
  let m := (k.trans MeasurableEquiv.prodComm)
  have hm : MeasurePreserving m := hv.comp hk
  have hμ : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr m) := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ)]
    exact (MeasurePreserving.id volume).prod hm
  rw [← Measure.volume_eq_prod,← Measure.volume_eq_prod,← hμ.integral_comp',← h.integral_comp']
  rfl

theorem two_halves (hL : 0 < L) {A B : ℝ × ℝ → ℝ}
    (hA : Integrable A (volume.prod volume)) (hB : Integrable B (volume.prod volume)) :
    (∫ x : Vec, (Ioo (-L) L).indicator (fun u => if u ≤ 0 then A (x 2,x 1)
        else B (x 2,x 1)) (x 0)) =
      L * ((∫ p, A p ∂(volume.prod volume)) + ∫ p, B p ∂(volume.prod volume)) := by
  let a := (Ioc (-L) 0).indicator (fun _ => (1:ℝ))
  let b := (Ioo 0 L).indicator (fun _ => (1:ℝ))
  have ha : Integrable a volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
  have hb : Integrable b volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioo_lt_top))
  have he (x : Vec) : (Ioo (-L) L).indicator (fun u => if u ≤ 0 then A (x 2,x 1)
      else B (x 2,x 1)) (x 0) = a (x 0)*A (x 2,x 1) + b (x 0)*B (x 2,x 1) := by
    simp only [a,b,indicator_apply,mem_Ioo,mem_Ioc]
    by_cases h : x 0 ≤ 0
    · simp [h,h.trans_lt hL,not_lt.mpr h]
    have h' := lt_of_not_ge h
    simp [h,h',show -L < x 0 by linarith]
  simp_rw [he]
  rw [triplet (fun u p => a u*A p + b u*B p),integral_add (ha.mul_prod hA) (hb.mul_prod hB),
    integral_prod_mul,integral_prod_mul]
  have ea : (∫ x, a x) = L := by
    simp [a,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,
      max_eq_left hL.le]
  rw [ea,show (∫ x, b x) = L by exact (open_length 0 L hL).trans (sub_zero _)]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.triplet
#print axioms Kasumi.Impact.Atlas.TrackingLens.two_halves
