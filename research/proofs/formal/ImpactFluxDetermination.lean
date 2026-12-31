import ImpactFluxForward

/-! At prescribed relative normal Mach above one the fixed-drop realization exists, with unique pressure and unique jump. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


variable {u N : ℝ} {b : Fluid}

theorem known (hu : 0 < u) (hn : 1 < N) :
    ∃! p : Fluid × ℝ, data a u p ∧ mach p = N := by
  have hw := strength_mem hn
  have hr := compressed a.g.exponent hw
  let r := ratio (alpha a.g.γ) (strength N)
  let c := initial_state a hu hr
  let e := jumpFor a.ρ u r
  have hh : data a u (c,e) := ⟨rfl,rfl,prescribed_pos a hu hr.1,prescribed_u a hu hr⟩
  have hM : mach (c,e) = N := by
    have ht := known_ratio a hh
    have he : c.r e = r := prescribed_r a hu hr
    rw [he] at ht
    apply strength_strict.injOn (supersonic a hh) hn
    unfold r ratio at ht
    have h := inv_injective ht.symm
    exact mul_left_cancel₀ (alpha_mem a.g.exponent).1.ne' (sub_right_inj.mp h)
  refine ⟨(c,e),⟨hh,hM⟩,?_⟩
  rintro ⟨b,d⟩ ⟨hb,hb'⟩
  apply injective a hb hh
  rw [forward a hb,forward a hh,hM,hb']

theorem pressure_rise (h : data a u (b,d)) (hm : mach (b,d) = N) :
    d = a.ρ*u^2/(alpha a.g.γ*strength N) := by
  have hn : 1 < N := hm ▸ supersonic a h
  have ha := alpha_mem a.g.exponent
  have hw := strength_mem hn
  have hz := denom_pos (Ioo_subset_Icc_self ha) (Ioo_subset_Ico_self hw)
  have hp := ha.1
  have ht := hw.1
  have he := jump_recover b (show 0 < d from h.2.2.1)
  have h₁ : b.ρ = a.ρ := h.2.1
  have h₂ : b.v d = u := h.2.2.2
  rw [h₁,h₂,known_ratio a h,hm,jumpFor,ratio,← one_div,
    div_sub_one hz.ne',sub_sub_cancel] at he
  exact he.symm.trans (by field_simp)

theorem upstream (h : data a u (b,d)) (hm : mach (b,d) = N) :
    b.P = d*(1-strength N)/(a.g.γ*(alpha a.g.γ*strength N)) := by
  have hn : 1 < N := hm ▸ supersonic a h
  have ha := alpha_mem a.g.exponent
  have hw := strength_mem hn
  have hz := denom_pos (Ioo_subset_Icc_self ha) (Ioo_subset_Ico_self hw)
  have hp := ha.1
  have ht := hw.1
  have hg : b.g = a.g := h.1
  have hq := zero_lt_one.trans a.g.exponent
  rw [← recover_pressure b h.2.2.1,hg,known_ratio a h,hm,effective,ratio,
    ← one_div,div_sub_one hz.ne',sub_sub_cancel]
  field_simp
  linear_combination -d*a.g.γ*alpha a.g.γ*(strength N)^2*alpha_product a.g.exponent

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.known
#print axioms Kasumi.Impact.CubicFlux.pressure_rise
#print axioms Kasumi.Impact.CubicFlux.upstream
