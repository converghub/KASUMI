import ImpactEntropicSwitch

/-! Construct compatible shots with prescribed exponents and width.
Density, pressure rise, internal energy and temperature are free.
The upstream pressure is a prescribed fraction of the upper pressure
allowed by the larger exponent. No formal cap is used as a gas. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo Set

def baseCap (d h x : ℝ) := (d/2)/x/h - d/2

variable {ρ θ d e x g h r : ℝ}

theorem base_positive (hh : 1 < h) (hd : 0 < d) (hx : 0 < x) (hs : h*x < 1) :
    0 < baseCap d h x := by
  rw [baseCap,sub_pos,lt_div_iff₀ (zero_lt_one.trans hh),lt_div_iff₀ hx,mul_assoc]
  exact mul_lt_of_lt_one_right (half_pos hd) hs

theorem prescribe (p : Range g h x) (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) (e : ℝ)
    (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ o : Shot, ∃ a b : Fluid, o.ρ = ρ ∧ o.θ = θ ∧ o.d = d ∧ o.e = e ∧
      o.p = r*baseCap d h x ∧ halfWidth o = x ∧
      Fits o a ∧ Fits o b ∧ a.g.γ = g ∧ b.g.γ = h ∧
      b.g.pInf = (1-r)*baseCap d h x ∧ a.heat o.d < b.heat o.d := by
  have hh := p.first.trans p.order
  have hp := base_positive hh hd p.width p.sound
  have h₀ := zero_lt_one.trans hh
  have hm := div_pos (half_pos hd) p.width
  have hn : r*baseCap d h x + d < (d/2)/x + d/2 := by
    have h₁ := mul_le_of_le_one_left hp.le hr.2
    have h₂ := div_lt_self hm hh
    unfold baseCap at h₁ ⊢
    linarith only [h₁,h₂]
  let o : Shot := ⟨ρ,r*baseCap d h x,d,(d/2)/x+d/2,e,θ,hρ,mul_nonneg hr.1 hp.le,
    hd,hn,hθ⟩
  have hw : halfWidth o = x := by
    change d/2/((d/2)/x+d/2-d/2) = x
    rw [add_sub_cancel_right,div_div_cancel₀ (half_pos hd).ne']
  have ht : h ≤ o.G := by
    rw [Shot.G,le_div_iff₀ o.mid_pos]
    change h*(r*baseCap d h x + d/2) ≤ (d/2)/x+d/2-d/2
    have e := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp.le hr.2) h₀.le
    unfold baseCap at e ⊢
    linarith only [e,mul_div_cancel₀ ((d/2)/x) h₀.ne']
  have hk : h ∈ o.allowed := by
    refine ⟨hh,ht,fun hq => ?_⟩
    rw [Shot.G,lt_div_iff₀ o.mid_pos,hq,zero_add]
    change h*(d/2) < (d/2)/x+d/2-d/2
    have hv := mul_lt_mul_of_pos_left (sub_pos.mp hp) h₀
    linarith only [hv,mul_div_cancel₀ ((d/2)/x) h₀.ne']
  have hj := o.open_allowed (show g ∈ Ioo 1 o.G from ⟨p.first,p.order.trans_le ht⟩)
  have ha := Shot.fits hj
  have hb := Shot.fits hk
  refine ⟨o,_,_,rfl,rfl,rfl,rfl,rfl,hw,ha,hb,rfl,rfl,?_,ha.heat_strict hb p.order⟩
  change ((d/2)/x+d/2-(h+1)/2*d)/h-r*baseCap d h x = _
  have hu : ((d/2)/x+d/2-(h+1)/2*d)/h = baseCap d h x := by
    rw [div_eq_iff h₀.ne',baseCap]
    linarith only [mul_div_cancel₀ ((d/2)/x) h₀.ne']
  rw [hu]
  ring

theorem prescribed_positive (p : Range g h x) (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d)
    (e : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ o : Shot, ∃ a b : Fluid, o.ρ = ρ ∧ o.θ = θ ∧ o.d = d ∧ o.e = e ∧
      o.p = r*baseCap d h x ∧ 0 < o.p ∧ halfWidth o = x ∧
      Fits o a ∧ Fits o b ∧ a.g.γ = g ∧ b.g.γ = h ∧ a.heat o.d < b.heat o.d ∧
      (a.production o.d < b.production o.d ↔ x < critical p.first p.order) ∧
      (a.production o.d = b.production o.d ↔ x = critical p.first p.order) ∧
      (b.production o.d < a.production o.d ↔ critical p.first p.order < x) := by
  obtain ⟨o,a,b,h₁,h₂,h₃,h₄,h₅,hw,ha,hb,he,hf,_,hl⟩ :=
    prescribe p hρ hθ hd e (Ioc_subset_Icc_self hr)
  have hp : 0 < o.p := h₅.symm ▸ mul_pos hr.1
    (base_positive (p.first.trans p.order) hd p.width p.sound)
  refine ⟨o,a,b,h₁,h₂,h₃,h₄,h₅,hp,hw,ha,hb,he,hf,hl,?_⟩
  rw [production_formula ha,production_formula hb,he,hf,hw,
    mul_lt_mul_iff_of_pos_left (unit_positive o),mul_right_inj' (unit_positive o).ne',
    mul_lt_mul_iff_of_pos_left (unit_positive o)]
  exact transition p.first p.order p.width p.sound

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.base_positive
#print axioms Kasumi.Impact.Entropic.prescribe
#print axioms Kasumi.Impact.Entropic.prescribed_positive
