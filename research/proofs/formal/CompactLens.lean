import CompactBend

/-! The derivative of the reciprocal heat curve in the compact coordinate attains its largest magnitude at the high-pressure end. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {F G H J : ℝ → ℝ}

def magnify (c : ℝ) (F G : ℝ → ℝ) (x : ℝ) := (1+c*x)^2*G x/(F x)^2
def model (c : ℝ) (F G : ℝ → ℝ) (x : ℝ) :=
  G 0/(F 0*c)/(1+c*x)-F 0/F x

theorem field_control (h : Shape F G H) (hc : 0<c) (h₀ : bend F G H 0=1/c) (hx : 0≤x) :
    0≤(1+c*x)*delta (F x) (G x) (H x) - 2*c*F x*G x := by
  have hl := (bend_mono h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx).trans_eq h₀
  rw [bend,sub_le_iff_le_add,div_le_iff₀ (h.turn x hx)] at hl
  have he := mul_le_mul_of_nonneg_left hl hc.le
  rwa [show c*(2*F x*G x)=2*c*F x*G x by ring,
      ←mul_assoc,mul_add,mul_div_cancel₀ _ hc.ne',←sub_nonneg] at he

theorem mag_deriv (h : Shape F G H) (hx : 0≤x) (c : ℝ) :
    HasDerivAt (magnify c F G) (-(1+c*x)*((1+c*x)*delta (F x) (G x) (H x)-
      2*c*F x*G x)/(F x)^3) x := by
  have hf := h.forward x hx
  have ha := (((hasDerivAt_id' x).const_mul c).const_add 1).pow 2
  have he := (ha.mul (h.diff' x hx)).div ((h.diff x hx).pow 2) (pow_ne_zero _ hf.ne')
  convert he using 1
  unfold delta
  field_simp;ring

theorem magnification (h : Shape F G H) (hc : 0<c) (h₀ : bend F G H 0=1/c) :
    AntitoneOn (magnify c F G) (Ici 0) := by
  apply decreasing
  intro x hx
  refine ⟨_,mag_deriv h hx c,?_⟩
  have hf := h.forward x hx
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (field_control h hc h₀ hx))
    (by positivity)

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.field_control
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.mag_deriv
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.magnification
