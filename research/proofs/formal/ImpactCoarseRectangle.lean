import ImpactCoarseBox

/-! A rectangular cut gives two exact contributions from within-side
shear and two from the jump of the side means. No constant-density
approximation across the discontinuity is made. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory

def Trace (f : Frame) (μ : Measure Vec) (ρ u K c : ℝ) :=
  ∀ᵐ p ∂μ, f.ρ p = ρ ∧ f.v 0 p = u ∧ f.v 1 p = 0 ∧ f.v 2 p = K*p 1+c

variable (B : Base) {f : Frame} {l x r a b K J c e u ρ : ℝ} {D : Front}

theorem box_trace (hl : l < r) (hb : 0 < area B) (hρ : 0 < ρ)
    (hm : Moments f (box B l r)) (ht : Trace f (box B l r) ρ u K c) :
    massCell f (box B l r) = ρ * ((r-l) * area B) ∧
    mean f (box B l r) 0 = u ∧ mean f (box B l r) 2 = K * midpoint B + c ∧
    variance f (box B l r) 0 = 0 ∧
    variance f (box B l r) 2 = massCell f (box B l r) * (K*height B)^2 / 24 := by
  obtain ⟨h₀,h₁,h₂⟩ := shear_cell B hl.le hm (ht.mono fun _ h => h.1)
    (ht.mono fun _ h => h.2.2.2)
  have hp : 0 < massCell f (box B l r) :=
    h₀.symm ▸ mul_pos hρ (mul_pos (sub_pos.mpr hl) hb)
  have hv := ht.mono (fun _ h => h.2.1)
  exact ⟨h₀,constant_mean hv hp,sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hp.ne'),
    one_velocity hm 0 u hv,h₂⟩

theorem rectangle (hl : l < x) (hr : x < r) (hb : 0 < area B)
    (hm : Moments f (box B l r))
    (hu : Trace f (box B l x) D.a D.u K c) (hv : Trace f (box B x r) D.b D.v J e) :
    let L := D.a * ((x-l)*area B)
    let R := D.b * ((r-x)*area B)
    resolved f (box B l r) - thermalCell f (box B l r) =
      pooled L R D.u D.v + pooled L R (K*midpoint B+c) (J*midpoint B+e) +
      (L * (K*height B)^2 + R * (J*height B)^2) / 24 := by
  intro L R
  rw [conservative_identity hm]
  rw [box_join B hl.le hr.le] at hm ⊢
  obtain ⟨ma,ua,va,hx,hy⟩ := box_trace B hl hb D.left
    (moments_mono hm (Measure.le_add_right le_rfl)) hu
  obtain ⟨mb,ub,vb,hz,hw⟩ := box_trace B hr hb D.right
    (moments_mono hm (Measure.le_add_left le_rfl)) hv
  have h₁ : ∀ᵐ p ∂box B l x + box B x r, f.v 1 p = 0 :=
    ae_add_measure_iff.mpr ⟨hu.mono (fun _ h => h.2.2.1),hv.mono (fun _ h => h.2.2.1)⟩
  rw [hidden,Fin.sum_univ_three,one_velocity hm 1 0 h₁,pair_variance hm 0,pair_variance hm 2,
    hx,hz,hy,hw,ua,ub,va,vb,ma,mb]
  unfold L R
  ring

theorem pooled_area (D : Front) (ha : 0 < a) (hb : 0 < b) (he : 0 < area B) :
    pooled (D.a * (a*area B)) (D.b * (b*area B)) D.u D.v =
      area B * jumpCost D a b := by
  have hp := cutMass_pos D ha.le hb.le (add_pos ha hb)
  rw [pooled,jumpCost,show D.a * (a*area B) + D.b * (b*area B) = cutMass D a b * area B by
    unfold cutMass; ring]
  field_simp
  ring

theorem shear_rectangle {w z : ℝ} (h : LayerCell f (slab w z) D x (fun p => K * p 1 + c))
    (hw : w ≤ l) (hl : l < x) (hr : x < r) (hz : r ≤ z) (hb : 0 < area B) :
    resolved f (box B l r) - thermalCell f (box B l r) =
      area B * (jumpCost D (x-l) (r-x) + cutMass D (x-l) (r-x) * (K*height B)^2 / 24) := by
  have hu : Trace f (box B l x) D.a D.u K c := by
    have hp := layer_mono h ((box_sub B).trans (slab_mono hw (hr.le.trans hz)))
    filter_upwards [hp.cut.states,hp.middle,hp.transverse,ae_mono (box_sub B) (slab_ae l x)]
      with p hd h₀ h₁ hx
    exact ⟨(hd.1 hx.2.1).1,(hd.1 hx.2.1).2,h₀,h₁⟩
  have hv : Trace f (box B x r) D.b D.v K c := by
    have hp := layer_mono h ((box_sub B).trans (slab_mono (hw.trans hl.le) hz))
    filter_upwards [hp.cut.states,hp.middle,hp.transverse,ae_mono (box_sub B) (slab_ae x r)]
      with p hd h₀ h₁ hx
    have hn : p ∉ Plane x := not_le.mpr hx.1
    exact ⟨(hd.2 hn).1,(hd.2 hn).2,h₀,h₁⟩
  have hm := moments_mono h.moments ((box_sub B).trans (slab_mono hw hz))
  rw [rectangle B hl hr hb hm hu hv,pooled_area B D (sub_pos.mpr hl) (sub_pos.mpr hr) hb]
  simp only [pooled,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,cutMass]
  ring

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.box_trace
#print axioms Kasumi.Impact.Coarse.rectangle
#print axioms Kasumi.Impact.Coarse.pooled_area
#print axioms Kasumi.Impact.Coarse.shear_rectangle
