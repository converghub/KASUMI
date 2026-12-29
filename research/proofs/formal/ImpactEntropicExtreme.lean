import ImpactEntropicMach
import ImpactEntropicDesign

/-! Allow unbounded exponents, as in the model. The same shot can
support a near-sonic and a very strong shock with equal production.
The incident heat ratio can exceed any prescribed number, even
with fixed positive density, temperature and pressure increment.
The absolute base pressure and secant are selected in the family. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo Set

structure Split (o : Shot) (a b : Fluid) (δ N M : ℝ) : Prop where
  first : Fits o a
  second : Fits o b
  order : a.g.γ < b.g.γ
  positive : 0 < o.p
  production : a.production o.d = b.production o.d
  weak : normal o a ∈ Ioo 1 (1+δ)
  strong : N < normal o b
  heat : M*a.heat o.d < b.heat o.d

variable {o : Shot} {a b : Fluid} {δ N M g ρ θ d r : ℝ}

theorem wide_split (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hp : 0 < o.p) (he : a.production o.d = b.production o.d)
    (hδ : 0 < δ) (hw : a.g.γ+(a.g.γ+1)/δ < b.g.γ)
    (hn : N^2*(a.g.γ+1) < b.g.γ) (hm : M*(a.g.γ+1) < b.g.γ) : Split o a b δ N M := by
  have h₁ := zero_lt_one.trans a.g.exponent
  have h₂ : 0 < a.g.γ+1 := by positivity
  obtain ⟨hl,hr⟩ := split_mach ha hb hg he.ge
  have h₀ : (a.g.γ+1)/(b.g.γ-a.g.γ) < δ := by
    rw [div_lt_iff₀ (sub_pos.mpr hg)]
    rw [←lt_sub_iff_add_lt',div_lt_iff₀ hδ] at hw
    rwa [mul_comm δ]
  have hc : N^2 < (b.g.γ+1)/(a.g.γ+1) :=
    (lt_div_iff₀ h₂).mpr (hn.trans (lt_add_one _))
  refine ⟨ha,hb,hg,hp,he,⟨normal_gt o a,?_⟩,?_,?_⟩
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [hl,h₀,hδ,sq_nonneg δ]
  · apply lt_of_pow_lt_pow_left₀ 2 (zero_lt_one.trans (normal_gt o b)).le
    linarith only [hc,hr]
  apply lt_of_mul_lt_mul_left _ h₂.le
  linarith only [heat_ratio ha hb hg,
    mul_lt_mul_of_pos_right (hm.trans (lt_add_one _)) (a.heat_pos o.rise)]

theorem extreme_pair (hg : 1 < g) (hδ : 0 < δ) (N M : ℝ) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hd : 0 < d) (e : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ o : Shot, ∃ a b : Fluid, o.ρ = ρ ∧ o.θ = θ ∧ o.d = d ∧ o.e = e ∧ a.g.γ = g ∧
      o.p = r*baseCap d b.g.γ (halfWidth o) ∧ b.g.pInf = (1-r)*baseCap d b.g.γ (halfWidth o) ∧
      Split o a b δ N M := by
  obtain ⟨h,ht⟩ := exists_gt (max (g+(g+1)/δ) (max (N^2*(g+1)) (M*(g+1))))
  obtain ⟨hw,hn,hm⟩ := (max_lt_iff.mp ht).imp_right max_lt_iff.mp
  have hx := zero_lt_one.trans hg
  have hh : g < h := (lt_add_of_pos_right _ (by positivity : 0 < (g+1)/δ)).trans hw
  have p := critical_range hg hh
  obtain ⟨o,a,b,h₁,h₂,h₃,h₄,h₅,hu,ha,hb,he,hf,hi,_⟩ :=
    prescribe p hρ hθ hd e (Ioc_subset_Icc_self hr)
  have hp : 0 < o.p := by
    rw [h₅]
    exact mul_pos hr.1 (base_positive (hg.trans hh) hd p.width p.sound)
  have hs : a.production o.d = b.production o.d := by
    rw [production_formula ha,production_formula hb,he,hf,hu,(critical_spec hg hh).2]
  refine ⟨o,a,b,h₁,h₂,h₃,h₄,he,by rw [hf,hu,h₅],by rw [hf,hu,hi],?_⟩
  exact wide_split ha hb (by rw [he,hf]; exact hh) hp hs hδ
    (by rw [he,hf]; exact hw) (by rw [he,hf]; exact hn) (by rw [he,hf]; exact hm)

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.wide_split
#print axioms Kasumi.Impact.Entropic.extreme_pair
