import ImpactTrackingLensApp
import ImpactArcProfileSlice

/-! Separating the comoving coordinate leaves the physical (z,y) cross-section. The two cold contributions use the exact graph cut in the arc profile theorem. -/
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


def transverse (c : Arc) := Ioc (-(c.R/2)) (c.R/2) ×ˢ Ioc (lowerY c.R) 2

def window (c : Arc) (F : ℝ × ℝ → ℝ) := (Ioo (-(c.R/2)) (c.R/2) ×ˢ
  Ioo (lowerY c.R) 2).indicator F

def layerSection (c : Arc) (a b : ℝ) := Ioc (-(c.R/2)) (c.R/2) ×ˢ Ioc a b

def stackValue (c : Arc) (A B C D : ℝ → ℝ) (p : ℝ × ℝ) :=
  if p.2 ≤ 0 then if p.2 ≤ height c.R p.1 then B p.2 else A p.2
  else if p.2 ≤ 1 then C p.2 else D p.2

def sectionValue (c : Arc) (A B C D : ℝ → ℝ) :=
  Rail.ArcProfile.reading (above c.R) A + Rail.ArcProfile.reading (Rail.ArcProfile.lower c.R) B +
    c.R * (∫ y in (0:ℝ)..1, C y) + c.R * (∫ y in (1:ℝ)..2, D y)

theorem split_first (F : ℝ → ℝ) (G : ℝ × ℝ → ℝ) :
    (∫ x : Vec, F (x 0) * G (x 2,x 1)) =
      (∫ w, F w) * ∫ p, G p ∂(volume.prod volume) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Axis => ℝ) 0
  let k := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have h : MeasurePreserving e :=
    measurePreserving_piFinSuccAbove (fun _ : Axis => (volume : Measure ℝ)) 0
  have hk : MeasurePreserving k :=
    measurePreserving_piFinTwo (fun _ => (volume : Measure ℝ))
  have hs : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  rw [← hs.integral_comp',← Measure.volume_eq_prod,← hk.integral_comp',
    ← integral_prod_mul,← Measure.volume_eq_prod,← h.integral_comp']
  rfl

theorem window_integral (F : ℝ × ℝ → ℝ) :
    (∫ p, window c F p ∂(volume.prod volume)) =
      ∫ p in transverse c, F p ∂(volume.prod volume) := by
  rw [window,integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),transverse,
    ← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

theorem layer_able {a b : ℝ} {C : ℝ → ℝ} (hC : ContinuousOn C (Icc a b)) :
    IntegrableOn (fun p : ℝ × ℝ => C p.2) (layerSection c a b) (volume.prod volume) := by
  have ht : ContinuousOn (fun p : ℝ × ℝ => C p.2)
      (Icc (-(c.R/2)) (c.R/2) ×ˢ Icc a b) :=
    hC.comp continuous_snd.continuousOn (fun _ h => h.2)
  exact (ht.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem layer_section {a b : ℝ} {C : ℝ → ℝ} (h : a ≤ b) (hC : ContinuousOn C (Icc a b)) :
    Rail.ArcProfile.reading (layerSection c a b) C = c.R * ∫ y in a..b, C y := by
  rw [Rail.ArcProfile.reading,layerSection,setIntegral_prod _ (layer_able c hC)]
  change (∫ _ in Ioc (-(c.R/2)) (c.R/2), ∫ y in Ioc a b, C y) = _
  rw [intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le
    (by linarith [c.radius] : -(c.R/2) ≤ c.R/2),intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem disjoint_stack (A B C D : ℝ → ℝ) :
    (transverse c).indicator (stackValue c A B C D) =
      (above c.R).indicator (fun p => A p.2) + (Rail.ArcProfile.lower c.R).indicator (fun p => B p.2) +
      (layerSection c 0 1).indicator (fun p => C p.2) +
      (layerSection c 1 2).indicator (fun p => D p.2) := by
  ext p
  have hy := Rail.ArcProfile.lo_lt c.radius
  simp only [indicator_apply,transverse,above,Rail.ArcProfile.lower,Rail.ArcProfile.strip,under,layerSection,stackValue,
    Pi.add_apply,mem_setOf_eq,mem_prod,mem_diff,mem_inter_iff,mem_Ioc]
  by_cases h₀ : p.2 ≤ 0
  · have h₁ : p.2 ≤ 1 := by linarith
    have h₂ : p.2 ≤ 2 := by linarith
    by_cases h : p.2 ≤ height c.R p.1 <;>
      simp [h₀,h₁,h₂,h,not_lt.mpr h₀,not_lt.mpr h₁]
  have hy' := hy.trans (lt_of_not_ge h₀)
  by_cases h₁ : p.2 ≤ 1
  · have h₂ : p.2 ≤ 2 := by linarith
    simp [h₀,h₁,h₂,hy',lt_of_not_ge h₀,not_lt.mpr h₁]
  simp [h₀,h₁,hy',lt_of_not_ge h₁]


variable {A B C D : ℝ → ℝ}

theorem pieces (hA : Continuous A) (hB : Continuous B)
    (hC : ContinuousOn C (Icc 0 1)) (hD : ContinuousOn D (Icc 1 2)) :
    Integrable (window c (stackValue c A B C D)) (volume.prod volume) ∧
    (∫ p, window c (stackValue c A B C D) p ∂(volume.prod volume)) =
      sectionValue c A B C D := by
  have hm := Rail.ArcProfile.strip_measurable c.R
  have hn := Rail.ArcProfile.under_measurable c.radius
  have ha := ((Rail.ArcProfile.strip_integrable hA).mono_set
    (show above c.R ⊆ Rail.ArcProfile.strip c.R from diff_subset)).integrable_indicator (hm.diff hn)
  have hb := ((Rail.ArcProfile.strip_integrable hB).mono_set
    (show Rail.ArcProfile.lower c.R ⊆ Rail.ArcProfile.strip c.R from inter_subset_left)
    ).integrable_indicator (hm.inter hn)
  have hw (a b : ℝ) : MeasurableSet (layerSection c a b) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hc := (layer_able c hC).integrable_indicator (hw 0 1)
  have hd := (layer_able c hD).integrable_indicator (hw 1 2)
  have hu : MeasurableSet (transverse c) := measurableSet_Ioc.prod measurableSet_Ioc
  constructor
  · rw [window,integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo),
      IntegrableOn,← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.prod_restrict]
    change IntegrableOn (stackValue c A B C D) (transverse c) (volume.prod volume)
    rw [← integrable_indicator_iff hu,disjoint_stack]
    exact ((ha.add hb).add hc).add hd
  rw [window_integral,← integral_indicator hu,disjoint_stack,sectionValue,
    ← layer_section c zero_le_one hC,← layer_section c (by norm_num : (1:ℝ) ≤ 2) hD]
  rw [integral_add' ((ha.add hb).add hc) hd, integral_add' (ha.add hb) hc,
    integral_add' ha hb,integral_indicator (show MeasurableSet (above c.R) from hm.diff hn),
    integral_indicator (show MeasurableSet (Rail.ArcProfile.lower c.R) from hm.inter hn),
    integral_indicator (hw 0 1),integral_indicator (hw 1 2)]
  rfl

theorem moving_cross_section (r : Rig) (g : Lens) (hT : 0 < T)
    (hA : Continuous A) (hB : Continuous B)
    (hC : ContinuousOn C (Icc 0 1)) (hD : ContinuousOn D (Icc 1 2))
    {F : Vec → ℝ} (hF : ∀ x, F x = stackValue c A B C D (x 2,x 1)) :
    area (shock r.D) F (mask r c g T (-(c.R/2)) (c.R/2)) =
      T * sectionValue c A B C D := by
  have he (x : Vec) :
      F x * mask r c g T (-(c.R/2)) (c.R/2) (face (shock r.D) x) =
        (Ioo 0 T).indicator (fun _ => (1:ℝ)) (x 0) *
          window c (stackValue c A B C D) (x 2,x 1) := by
    rw [on_wave,hF,patch,window]
    simp only [indicator_apply,mem_prod,Rail.ArcProfile.lowerY]
    split_ifs <;> first | tauto | simp
  rw [area,show (fun x => F x * mask r c g T (-(c.R/2)) (c.R/2) (face (shock r.D) x)) =
      _ from funext he,split_first,open_length _ _ hT,sub_zero,(pieces c hA hB hC hD).2]

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.split_first
#print axioms Kasumi.Impact.Atlas.TrackingLens.window_integral
#print axioms Kasumi.Impact.Atlas.TrackingLens.layer_able
#print axioms Kasumi.Impact.Atlas.TrackingLens.layer_section
#print axioms Kasumi.Impact.Atlas.TrackingLens.disjoint_stack
#print axioms Kasumi.Impact.Atlas.TrackingLens.pieces
#print axioms Kasumi.Impact.Atlas.TrackingLens.moving_cross_section
