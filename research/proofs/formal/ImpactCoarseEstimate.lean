import ImpactCoarseGradient

/-! Mesh error for the actual transported gas, two liquid streams and
loaded plate. The transported label is continuous at the shock by the
mass jump condition. No bound on the mean transverse Mach number enters. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Finset

variable (I : Incident) (t : ℝ) {x y : ℝ}

theorem transport_order (h : x ≤ y) :
    transported I t x ≤ transported I t y ∧
    transported I t y - transported I t x ≤ I.a.r I.d * (y-x) := by
  have hr := I.a.r_gt I.strong
  have hp := I.a.r_pos I.strong.le
  have he : I.a.r I.d * (I.s*t - I.v*t) = I.s*t := by
    rw [←sub_mul,←mul_assoc]
    exact congrArg (· * t) (I.a.mass I.strong.le)
  unfold transported
  split_ifs with hx hy hy
  · exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hp.le,by linarith only []⟩
  · have hl := mul_le_mul_of_nonneg_left (sub_le_sub_right hx (I.v*t)) hp.le
    have hu := mul_le_mul_of_nonneg_right hr.le (sub_nonneg.mpr (le_of_not_ge hy))
    constructor <;> linarith only [hl,hu,he,hy]
  · exact False.elim (hx (h.trans hy))
  exact ⟨h,le_mul_of_one_le_left (sub_nonneg.mpr h) hr.le⟩

theorem transport_lipschitz (x y : ℝ) :
    |transported I t x - transported I t y| ≤ I.a.r I.d * |x-y| := by
  rcases le_total x y with h|h
  · obtain ⟨hl,hr⟩ := transport_order I t h
    rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hr
  obtain ⟨hl,hr⟩ := transport_order I t h
  rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr h)]
  exact hr

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {t}
  {C : Type*} [Fintype C] {m : C → Measure Vec} {H Y K : ℝ}

def labelRange (t : ℝ) := Set.Icc (transported S.gas t w.left) (transported S.gas t 0)

theorem has_gas_gradient (t : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ labelRange w t, |deriv S.f x| ≤ K := by
  have hc := S.smooth_f.continuous_deriv (by norm_num)
  obtain ⟨B,hB⟩ := (show IsCompact (labelRange w t) from isCompact_Icc).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max 0 B,le_max_left _ _,fun x hx =>
    (Real.norm_eq_abs _).symm.le.trans ((hB x hx).trans (le_max_right _ _))⟩

theorem gas_slope (h : S.Oriented) (ht : t ∈ Set.Icc w.start 0)
    (hk : 0 ≤ K) (hK : ∀ x ∈ labelRange w t, |deriv S.f x| ≤ K) :
    Slope (stateAt d w b i t) (slab w.left 0) 0 (K * S.gas.a.r S.gas.d) := by
  have hs := gas_layer d w b i h ht
  refine ⟨mul_nonneg hk (S.gas.a.r_pos S.gas.strong.le).le,w.left,0,
    fun x => S.f (transported S.gas t x),?_,?_⟩
  · filter_upwards [slab_ae w.left 0,hs.transverse] with p hp hv
    exact ⟨⟨hp.1.le,hp.2.1⟩,hv⟩
  have hu {x} (hx : x ∈ Set.Icc w.left 0) : transported S.gas t x ∈ labelRange w t :=
    ⟨(transport_order S.gas t hx.1).1,(transport_order S.gas t hx.2).1⟩
  intro x hx y hy
  have hl := (convex_Icc (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => S.smooth_f.differentiable (by norm_num) z)
    (fun z hz => (Real.norm_eq_abs _).le.trans (hK z hz)) (hu hy) (hu hx)
  simp only [Real.norm_eq_abs] at hl
  rw [mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left (transport_lipschitz S.gas t x y) hk)

theorem gas_estimate (h : S.Oriented) (ht : t ∈ Set.Icc w.start 0)
    (hk : 0 ≤ K) (hK : ∀ x ∈ labelRange w t, |deriv S.f x| ≤ K)
    (hm : slab w.left 0 = ∑ j, m j) (hh : 0 ≤ H) (hd : ∀ j, Width 0 H (m j)) :
    let f := stateAt d w b i t
    (∑ j, hidden f (m j)) ≤ jumpCost (compressionFront S.gas) H H +
      massCell f (slab w.left 0) * (K * S.gas.a.r S.gas.d * H)^2 / 8 :=
  layer_upper (gas_layer d w b i h ht) (gas_slope d w b i h ht hk hK) hm hh hd hd

theorem layer_mass {f : Frame} {D : Front} {l x r : ℝ} {v : Vec → ℝ}
    (h : LayerCell f (slab l r) D x v) (hl : l ≤ x) (hr : x ≤ r) :
    massCell f (slab l r) = D.a * (x-l) + D.b * (r-x) := by
  rw [(cut_moments h.moments h.cut).1,(slab_cut_volumes hl hr).1,(slab_cut_volumes hl hr).2]
  rfl

theorem water_estimate (h : S.Oriented) (ht : 0 < t) (he : t ≤ S.arrive)
    (hm : slab (S.water.v*t) S.depth = ∑ j, m j) (hh : 0 ≤ H)
    (hd : ∀ j, Width 0 H (m j)) (hy : ∀ j, Width 1 Y (m j)) :
    (∑ j, hidden (stateAt d w b i t) (m j)) ≤ jumpCost (compressionFront S.water) H H +
      waterMass S * (d.α * Y)^2 / 8 := by
  have hl := liquid_layer d w b i h ht he
  have heq : massCell (stateAt d w b i t) (slab (S.water.v*t) S.depth) = waterMass S := by
    rw [layer_mass hl (mul_le_mul_of_nonneg_right S.water.faster.le ht.le)
      ((mul_le_mul_of_nonneg_left he S.water.speed_pos.le).trans_eq S.timing)]
    have h₀ := front_balance S t
    simp only [width,path_pos,still_pos,zero_add,sub_zero] at h₀
    exact h₀
  have hu := layer_upper hl (shear_slope hl d.shear.le) hm hh hd hy
  rwa [heq] at hu

theorem steel_estimate (h : S.Oriented) (ht : S.arrive < t) (he : t ≤ w.finish)
    (hm : slab (solidEdge S t) w.right = ∑ j, m j) (hh : 0 ≤ H)
    (hd : ∀ j, Width 0 H (m j)) (hy : ∀ j, Width 1 Y (m j)) :
    (∑ j, hidden (stateAt d w b i t) (m j)) ≤ jumpCost (plateFront S h) H H +
      steelMass w * (d.rate * Y)^2 / 8 := by
  have hl := plate_layer d w b i h ht he
  have hs : solidEdge S t ≤ solidTip S t :=
    add_le_add_left (mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr ht.le)) _
  have hv : solidTip S t ≤ w.right :=
    (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right he _) S.solid.speed.le) _).trans
      w.final
  have heq : massCell (stateAt d w b i t) (slab (solidEdge S t) w.right) = steelMass w := by
    rw [layer_mass hl hs hv]
    have h₀ := plate_balance w h t
    simp only [width,aligned,path_pos,still_pos] at h₀
    exact h₀
  have hu := layer_upper hl (shear_slope hl d.strain.le) hm hh hd hy
  rwa [heq] at hu

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.transport_order
#print axioms Kasumi.Impact.Coarse.transport_lipschitz
#print axioms Kasumi.Impact.Coarse.has_gas_gradient
#print axioms Kasumi.Impact.Coarse.gas_slope
#print axioms Kasumi.Impact.Coarse.gas_estimate
#print axioms Kasumi.Impact.Coarse.layer_mass
#print axioms Kasumi.Impact.Coarse.water_estimate
#print axioms Kasumi.Impact.Coarse.steel_estimate
