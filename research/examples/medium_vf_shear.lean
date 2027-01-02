import medium_vf_chart

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
open Set Filter
open scoped Topology NNReal

variable {M κ : ℝ} (hM : 1 < M) (hκ : 0 < κ)

abbrev Profile2 := ℝ → ℝ → ℝ
abbrev Shear := ℝ → ℝ → ℝ → ℝ

def Regular (F : Profile2) : Prop :=
  (∀ y, Differentiable ℝ (fun a => F a y)) ∧ (∀ a, Differentiable ℝ (F a))

def axial (hM : 1 < M) (hκ : 0 < κ) (F : Profile2) : Shear :=
  fun t x y => F (travel hM hκ x - t) y

def sp (hM : 1 < M) (hκ : 0 < κ) (x : ℝ) := vol M κ (travel hM hκ x)
def speed (hM : 1 < M) (hκ : 0 < κ) (x : ℝ) := M * sp hM hκ x
def dil (hM : 1 < M) (hκ : 0 < κ) (x : ℝ) :=
  slope M κ (travel hM hκ x) / sp hM hκ x

def Transport (u t x y : ℝ) (w : Shear) : Prop :=
  ∃ d, HasDerivAt (fun r => w r x y) (-(u*d)) t ∧ HasDerivAt (fun r => w t r y) d x

theorem transport_energy {t x y u : ℝ} {w : Shear} (hw : Transport u t x y w) :
    Transport u t x y (fun s r b => (w s r b)^2/2) := by
  obtain ⟨d,ht,hx⟩ := hw
  exact ⟨_,((ht.pow 2).div_const 2).congr_deriv (by dsimp; ring),(hx.pow 2).div_const 2⟩

include hM hκ

theorem sp_pos (x : ℝ) : 0 < sp hM hκ x := vol_pos hM κ _

theorem speed_pos (x : ℝ) : 0 < speed hM hκ x :=
  mul_pos (one_pos.trans hM) (sp_pos hM hκ _)

theorem divergence (x : ℝ) :
    HasDerivAt (speed hM hκ) (dil hM hκ x) x := by
  refine (((vol_rate hM hκ _).comp x (travel_rate hM hκ x)).const_mul M).congr_deriv ?_
  have hm := one_pos.trans hM
  have hv := vol_pos hM κ (travel hM hκ x)
  unfold dil sp
  field_simp
  ring

theorem transport {F : Profile2} (hf : Regular F) (t x y : ℝ) :
    Transport (speed hM hκ x) t x y (axial hM hκ F) := by
  have hw := (hf.1 y (travel hM hκ x - t)).hasDerivAt
  have hx := hw.comp (h₂ := fun b => F b y) x ((travel_rate hM hκ x).sub_const t)
  have ht := hw.comp (h₂ := fun b => F b y) t ((hasDerivAt_id' t).const_sub (travel hM hκ x))
  exact ⟨_,ht.congr_deriv (by
    change _ * (-1:ℝ) = -(speed hM hκ x * (_ * (speed hM hκ x)⁻¹))
    have hp := speed_pos hM hκ x
    field_simp),hx⟩

/-- The two potentially nonzero components of curl at a fixed particle label.
The tangent component is amplified by compression in the layer. -/
theorem curl_at {F : Profile2} (hf : Regular F) (a t y : ℝ) :
    let x := position M κ (a+t)
    let w := axial hM hκ F
    w t x y = F a y ∧
    HasDerivAt (w t x) (deriv (F a) y) y ∧
    HasDerivAt (fun r => w t r y) (deriv (fun b => F b y) a / (M*vol M κ (a+t))) x := by
  dsimp only
  unfold axial
  rw [travel_at hM hκ,add_sub_cancel_right]
  refine ⟨rfl,(hf.2 a y).hasDerivAt,?_⟩
  have hh := ((hf.1 y a).hasDerivAt).comp_of_eq (position M κ (a+t))
    ((travel_rate hM hκ _).sub_const t) (by rw [travel_at hM hκ,add_sub_cancel_right])
  rw [travel_at hM hκ,← div_eq_mul_inv] at hh
  exact hh

theorem curl_jump {F : Profile2} (hf : Regular F) (a y : ℝ) :
    let f t := -(deriv (fun r => axial hM hκ F t r y) (position M κ (a+t)))
    let w := -deriv (fun b => F b y) a / M
    Tendsto f atBot (𝓝 w) ∧ Tendsto f atTop (𝓝 (w / down M)) := by
  have he (t) := (curl_at hM hκ hf a t y).2.2.deriv
  dsimp only
  simp_rw [he,← neg_div]
  have hm := one_pos.trans hM
  have hl : Tendsto (fun t => a + t) atBot atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_le_atBot (b-a)] with c hc using by linarith
  have hr : Tendsto (fun t => a + t) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b-a)] with c hc using by linarith
  have l := (upstream_vol hM hκ).comp hl
  have r := (downstream_vol hM hκ).comp hr
  have hd (q : ℝ) : q / M / down M = q / (M*down M) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring
  rw [hd]
  constructor
  · simpa only [Function.comp_apply,id_eq,mul_one] using
      (tendsto_const_nhds (x := -deriv (fun b => F b y) a)).div (l.const_mul M) (by positivity)
  · exact tendsto_const_nhds.div (r.const_mul M) (mul_pos hm (down_pos hM)).ne'

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.transport_energy
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.sp_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.speed_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.divergence
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.transport
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.curl_at
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.curl_jump
