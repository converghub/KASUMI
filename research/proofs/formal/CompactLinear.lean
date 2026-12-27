import CompactLens

/-! For the reciprocal heat curve, a secant between any two depths is controlled by a rational fractional linear map. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {F G H J : ℝ → ℝ}

theorem model_diff (h : Shape F G H) (hc : 0<c) (hx : 0≤x) :
    HasDerivAt (model c F G)
      ((magnify c F G x-magnify c F G 0)*F 0/(1+c*x)^2) x := by
  have hf := h.forward x hx
  have h₀ := h.forward 0 le_rfl
  have ht : 0<1+c*x := by positivity
  have ha := (hasDerivAt_const x (G 0/(F 0*c))).div
    (((hasDerivAt_id' x).const_mul c).const_add 1) ht.ne'
  have hb := (hasDerivAt_const x (F 0)).div (h.diff x hx) hf.ne'
  convert ha.sub hb using 1
  unfold magnify
  rw [mul_zero,add_zero]
  field_simp;ring

theorem model_mono (h : Shape F G H) (hc : 0<c) (h₀ : bend F G H 0=1/c) :
    AntitoneOn (model c F G) (Ici 0) := by
  apply decreasing
  intro x hx
  have he := magnification h hc h₀ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  exact ⟨_,model_diff h hc hx,div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (h.forward 0 le_rfl).le)
    (sq_nonneg _)⟩

theorem reciprocal (h : Shape F G H) (hc : 0<c) (h₀ : bend F G H 0=1/c)
    (hx : 0≤x) (hxy : x≤y) :
    F 0/F x-F 0/F y ≤ G 0/(F 0*c)*(1/(1+c*x)-1/(1+c*y)) := by
  have he := model_mono h hc h₀ (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hxy)) hxy
  unfold model at he
  simp only [mul_sub,←mul_div_assoc,mul_one]
  linarith only [he]

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.model_diff
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.model_mono
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.reciprocal
