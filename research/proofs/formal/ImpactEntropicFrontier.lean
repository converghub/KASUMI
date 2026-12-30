import ImpactEntropicObservation

/-! Exact spectrum of simultaneous nonidentification across shots.
The normalized compression width has a universal sharp upper endpoint.
Every smaller positive width occurs at positive pressure, with
arbitrary prescribed density, pressure rise, energy and temperature.

This module also imports the trial-level results. See complete_iff
for fixed-shot recovery, unbounded_hidden for extreme ambiguity,
station_guarantees for the physical probe, reduced_guarantee and
reduced_decoding for the smaller primary readout. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo Set

variable {o : Shot} {a b : Fluid} {x g h ρ θ d r : ℝ}

theorem critical_below (hg : 1 < g) (hh : g < h) : critical hg hh < inflection := by
  have p := critical_range hg hh
  have h₁ := lt_mul_of_one_lt_left p.width hg
  have h₂ := mul_lt_mul_of_pos_right hh p.width
  have hu := (width_lt (hg.trans hh) p.width.le p.sound)
  by_contra! hn
  have k := falling p.width h₁ ((peak_low hn).trans_le h₁.le) h₂ p.sound
  rw [←secant_eq hg p.width,←secant_eq (hg.trans hh) p.width] at k
  exact (critical_spec hg hh).2.not_gt k

theorem critical_of_width (hx : x ∈ Ioo 0 inflection) :
    ∃ g h : ℝ, ∃ hg : 1 < g, ∃ hh : g < h, x = critical hg hh := by
  have hs := hx.2.trans inflection_lt_one
  let q : Shot := ⟨1,0,2*x,1+x,0,1,zero_lt_one,le_rfl,mul_pos zero_lt_two hx.1,
    by linarith only [hs],zero_lt_one⟩
  have hw : halfWidth q = x := by
    change 2*x/2/(1+x-2*x/2) = x
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),add_sub_cancel_right,div_one]
  have hu : ¬ identifies q := by
    rw [zero_base (show q.p = 0 from rfl),hw,not_le]
    exact hx.2
  obtain ⟨hl,hr⟩ := (nonidentifying_iff q).mp hu
  obtain ⟨a,b,ha,hb,hg,he,_⟩ := collision hl hr
  exact ⟨_,_,a.g.exponent,hg,hw.symm.trans ((production_order ha hb hg).2.1.mp he)⟩

theorem critical_spectrum :
    {x | ∃ g h : ℝ, ∃ hg : 1 < g, ∃ hh : g < h, x = critical hg hh} = Ioo 0 inflection := by
  ext x
  refine ⟨?_,critical_of_width⟩
  rintro ⟨g,h,hg,hh,rfl⟩
  exact ⟨(critical_range hg hh).width,critical_below hg hh⟩

theorem critical_pair (hg : 1 < g) (hh : g < h) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hd : 0 < d) (e : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ o : Shot, ∃ a b : Fluid, o.ρ = ρ ∧ o.θ = θ ∧ o.d = d ∧ o.e = e ∧
      o.p = r*baseCap d h (critical hg hh) ∧ 0 < o.p ∧ halfWidth o = critical hg hh ∧
      Fits o a ∧ Fits o b ∧ a.g.γ = g ∧ b.g.γ = h ∧
      a.heat o.d < b.heat o.d ∧ a.production o.d = b.production o.d ∧
      ∀ A : StiffPhase.EOS,
      (∃ R : Fluid, R.p = o.p ∧ R.g = A ∧ R.Z o.d = o.Z ∧ ∀ C, matched C o a b R) ∧
      (∃! R : Fluid, Receiver o a b A R ∧ ∀ C, unmatched C o a b R) := by
  obtain ⟨o,a,b,h₁,h₂,h₃,h₄,h₅,hp,hw,ha,hb,he,hf,hq,_,hs,_⟩ :=
    prescribed_positive (critical_range hg hh) hρ hθ hd e hr
  have hm := hs.mpr rfl
  exact ⟨o,a,b,h₁,h₂,h₃,h₄,h₅,hp,hw,ha,hb,he,hf,hq,hm,
    both_receivers ha hb (by rw [he,hf]; exact hh) hm hp⟩

def attainable (ρ θ d e r x : ℝ) :=
  ∃ o : Shot, ∃ a b : Fluid, o.ρ = ρ ∧ o.θ = θ ∧ o.d = d ∧ o.e = e ∧
    o.p = r*baseCap d b.g.γ x ∧ 0 < o.p ∧ halfWidth o = x ∧
    Fits o a ∧ Fits o b ∧ a.g.γ < b.g.γ ∧ a.heat o.d < b.heat o.d ∧
    a.production o.d = b.production o.d ∧
    ∀ A : StiffPhase.EOS,
    (∃ R : Fluid, R.p = o.p ∧ R.g = A ∧ R.Z o.d = o.Z ∧ ∀ C, matched C o a b R) ∧
    (∃! R : Fluid, Receiver o a b A R ∧ ∀ C, unmatched C o a b R)

theorem coupled_spectrum (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d)
    (e : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
    {x | attainable ρ θ d e r x} = Ioo 0 inflection := by
  ext x
  constructor
  · rintro ⟨o,a,b,_,_,_,_,_,_,rfl,ha,hb,hg,_,he,_⟩
    exact ⟨positive o,((production_order ha hb hg).2.1.mp he).trans_lt
      (critical_below a.g.exponent hg)⟩
  intro hx
  obtain ⟨g,h,hg,hh,rfl⟩ := critical_of_width hx
  obtain ⟨o,a,b,h₁,h₂,h₃,h₄,h₅,hp,hw,ha,hb,he,hf,hq,hs,hc⟩ :=
    critical_pair hg hh hρ hθ hd e hr
  exact ⟨o,a,b,h₁,h₂,h₃,h₄,by rw [hf,h₅],hp,hw,ha,hb,by rw [he,hf]; exact hh,hq,hs,hc⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.critical_below
#print axioms Kasumi.Impact.Entropic.critical_of_width
#print axioms Kasumi.Impact.Entropic.critical_spectrum
#print axioms Kasumi.Impact.Entropic.critical_pair
#print axioms Kasumi.Impact.Entropic.coupled_spectrum
