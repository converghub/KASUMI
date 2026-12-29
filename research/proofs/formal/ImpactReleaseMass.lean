import ImpactRelease

/-! The liquid mass in the reflected fan grows linearly. Its slope is
the difference of endpoint acoustic impedances. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

theorem product {a e : ℝ} (he : a ≤ e) (f g : ℝ → ℝ) :
    (∫ z in reference a e, f (z 0) * g (z 1)) =
    (∫ t in a..e, f t) * ∫ v in (0:ℝ)..1, g v := by
  let E : ℝ × Vec ≃ᵐ X :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have hp : MeasurePreserving E :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm _
  have hs : E ⁻¹' reference a e = Set.Icc a e ×ˢ footprint 0 1 := by
    ext p
    rw [Set.mem_preimage,reference_iff,Set.mem_prod,footprint_iff]
    rfl
  rw [←hp.setIntegral_preimage_emb E.measurableEmbedding,hs,Measure.volume_eq_prod,
    ←footprint_time zero_le_one g,intervalIntegral.integral_of_le he,←integral_Icc_eq_integral_Ioc]
  exact setIntegral_prod_mul f (fun y : Vec => g (y 0)) _ _

variable (a : Fluid) (u x t : ℝ) {q e : ℝ}

def slope (a : Fluid) (q : ℝ) := a.ρ * a.c - Fan.rhoStar a q * Fan.cStar a q

theorem mass_integral (hq : -a.P < q) (hn : q < 0) :
    (∫ s in Fan.head a u..Fan.tail a u q, Fan.rho a u s) = slope a q := by
  have hc : ∀ s ∈ Set.uIcc (Fan.head a u) (Fan.tail a u q), 0 < Fan.C a u s := by
    rw [Set.uIcc_of_le (Fan.ordered a u hq hn).1.le]
    exact fun _ hs => Fan.C_pos a u hq hs.2
  have hi : ContinuousOn (Fan.rho a u) (Set.uIcc (Fan.head a u) (Fan.tail a u q)) :=
    fun s hs => (Fan.rho_deriv a u (hc s hs)).continuousAt.continuousWithinAt
  have hd (s) (hs : s ∈ Set.uIcc (Fan.head a u) (Fan.tail a u q)) :
      HasDerivAt (fun v => -(Fan.rho a u v * Fan.C a u v)) (Fan.rho a u s) s := by
    apply ((Fan.rho_deriv a u (hc s hs)).mul (Fan.C_deriv a u s)).neg.congr_deriv
    rw [div_mul_cancel₀ _ (hc s hs).ne',←Fan.slope_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable]
  obtain ⟨hC,_,hr,_⟩ := Fan.head_values a u
  obtain ⟨_,hr',_⟩ := Fan.tail_values a u hq
  simp only [slope,hC,hr,Fan.C_tail,hr']
  ring

theorem slope_pos (hq : -a.P < q) (hn : q < 0) : 0 < slope a q := by
  have ho := (Fan.ordered a 0 hq hn).1
  rw [←mass_integral a 0 hq hn]
  have hp : ∀ s ∈ Set.Icc (Fan.head a 0) (Fan.tail a 0 q), 0 < Fan.C a 0 s :=
    fun _ hs => Fan.C_pos a 0 hq hs.2
  apply intervalIntegral.integral_pos ho
  · exact fun s hs => (Fan.rho_deriv a 0 (hp s hs)).continuousAt.continuousWithinAt
  · exact fun s hs => (Fan.rho_pos a 0 (hp s (Set.Ioc_subset_Icc_self hs))).le
  exact ⟨_,⟨le_rfl,ho.le⟩,Fan.rho_pos a 0 (hp _ ⟨le_rfl,ho.le⟩)⟩

theorem fan_marginal (hq : -a.P < q) (hn : q < 0) (he : t ≤ e) (f : ℝ → ℝ) :
    bulk t e (left a u x t) (right a u x t q)
      (fun z => Fan.rho a u (Fan.xi x t z) * f (z 0)) =
    slope a q * ∫ v in t..e, (v-t) * f v := by
  let c := Fan.head a u
  let h := Fan.tail a u q
  have hw : (∫ v in (0:ℝ)..1, (h-c)*Fan.rho a u (c+(h-c)*v)) = slope a q := by
    rw [←mass_integral a u hq hn,intervalIntegral.integral_of_le (Fan.ordered a u hq hn).1.le,
      ←integral_Icc_eq_integral_Ioc,fibre_integral (Fan.rho a u) (Fan.ordered a u hq hn).1.le,
      integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
  rw [←Apex.weighted_eq_bulk (widening a u x t hq hn),Apex.weighted,←hw,mul_comm,
    ←product he (fun v => (v-t) * f v) (fun v => (h-c)*Fan.rho a u (c+(h-c)*v))]
  apply integral_congr_ae
  filter_upwards [Apex.ae_reference t e] with z hz
  rw [left,right,Fan.ray_rate a u x t q hz.2]
  simp only [chart,Matrix.cons_val_zero,width,path_pos,c,h,Fan.raySpeed]
  ring

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.product
#print axioms Kasumi.Impact.Film.Release.mass_integral
#print axioms Kasumi.Impact.Film.Release.slope_pos
#print axioms Kasumi.Impact.Film.Release.fan_marginal
