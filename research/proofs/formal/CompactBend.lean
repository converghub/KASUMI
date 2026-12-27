import CompactScatter

/-! A nonpositive Schwarzian bounds the reciprocal slope by the fractional linear map with matching second-order data at zero. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {F G H J : ℝ → ℝ}

def delta (x y z : ℝ) := 2*y^2-x*z
def bend (F G H : ℝ → ℝ) (x : ℝ) := 2*F x*G x/delta (F x) (G x) (H x)-x

theorem decreasing {f : ℝ → ℝ} (h : ∀ x, 0≤x → ∃ d, HasDerivAt f d x ∧ d≤0) :
    AntitoneOn f (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨d,hd,hh⟩ := h x (interior_subset hx)
  rwa [hd.deriv]

theorem delta_pos (hy : 0<y) (h : x*z≤y^2) : 0<delta x y z := by
  unfold delta
  linarith only [sq_pos_of_pos hy,h]

theorem bend_deriv {j : ℝ} (hF : HasDerivAt F y x) (hG : HasDerivAt G z x)
    (hH : HasDerivAt H j x) (hg : G x=y) (hh : H x=z)
    (h : 0<delta (F x) y z) :
    HasDerivAt (bend F G H)
      (-(F x)^2*(3*z^2-2*y*j)/(delta (F x) y z)^2) x := by
  have he := ((hF.const_mul 2).mul hG).div
    (((hG.pow 2).const_mul 2).sub (hF.mul hH))
    (by rw [hg,hh];exact h.ne')
  convert he.sub (hasDerivAt_id' x) using 1
  rw [hg,hh]
  unfold delta at *
  field_simp
  ring

structure Shape (F G H : ℝ → ℝ) : Prop where
  forward : ∀ x, 0≤x → 0<F x
  rises : ∀ x, 0≤x → 0<G x
  diff : ∀ x, 0≤x → HasDerivAt F (G x) x
  diff' : ∀ x, 0≤x → HasDerivAt G (H x) x
  turn : ∀ x, 0≤x → 0<delta (F x) (G x) (H x)
  schwarz : ∀ x, 0≤x → ∃ j, HasDerivAt H j x ∧ 0≤3*(H x)^2-2*G x*j

theorem bend_mono (h : Shape F G H) : AntitoneOn (bend F G H) (Ici 0) := by
  apply decreasing
  intro x hx
  obtain ⟨j,hd,hj⟩ := h.schwarz x hx
  refine ⟨_,bend_deriv (h.diff x hx) (h.diff' x hx) hd rfl rfl (h.turn x hx),?_⟩
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hj) (sq_nonneg _)

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.decreasing
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.delta_pos
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.bend_deriv
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.bend_mono
