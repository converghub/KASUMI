import medium_rv_grid

/-! Sharp pressure errors and energy corrections at the physical time.
The maximum pressure error occurs at the turning point, whereas the
radial kinetic energy correction vanishes there. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Radial Set Filter

variable (n : ℕ) {d : LoadModel} {c κ : ℝ} (hd : ShellPositive d)
  (hb : 0 < d.b) (hc : 0 < c) (hk : 0 ≤ κ) (a : ℝ)

theorem shifted_error {n : ℕ} (t x : ℝ) (i : Fin (n+1))
    (hx : x ∈ Icc (node i - step n) (node i)) :
    |pressure (shifted n hd hb hc hk a) (state n c a κ t) i - effective c a κ (t-1) x| ≤
      c*step n ∧
    |therm (state n c a κ t) i - Radial.invariant c a κ (t-1) x / (scale c (t-1))^2| ≤
      c*step n :=
  sample_error hd hb hc hk a (t-1) x i hx

theorem shifted_error_sharp :
    |pressure (shifted n hd hb hc hk a) (state n c a κ 1) 0 - effective c a κ 0 0| =
      c*step n ∧
    |therm (state n c a κ 1) 0 - Radial.invariant c a κ 0 0 / (scale c 0)^2| =
      c*step n := by
  unfold state
  rw [sub_self]
  exact sample_error_sharp hd hb hc hk a n

theorem shifted_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t x : ℝ, x ∈ Icc 0 (1/2:ℝ) → ∃ i : Fin (n+1),
      x ∈ Icc (node i - step n) (node i) ∧
      x / node i * Q (state n c a κ t) i = 2*x*scale c (t-1) ∧
      x / node i * H (state n c a κ t) i = 2*c*(t-1)*x ∧
      |pressure (shifted n hd hb hc hk a) (state n c a κ t) i -
        effective c a κ (t-1) x| < ε ∧
      |therm (state n c a κ t) i - Radial.invariant c a κ (t-1) x / (scale c (t-1))^2| < ε := by
  filter_upwards [sample_limit hd hb hc hk a ε hε] with n hn
  exact fun t x hx => hn (t-1) x hx

variable {F : ℝ → ℝ}

theorem shifted_total (hF : Continuous F) (t : ℝ) :
    inside (state n c a κ t) +
      (∑ i, kinetic (shifted n hd hb hc hk a) (state n c a κ t) i) +
      (∫ x in (0:ℝ)..(1/2), (F x)^2/2) = gasTotal c a κ F (t-1) - c*step n/4 :=
  sample_total n hd hb hc hk hF a (t-1)

/-- Both descriptions include the identical sleeve kinetic energy at time t.
The exact shear integral is restored on the discrete side. -/
theorem shifted_mechanical (hF : Continuous F) (β s t : ℝ) :
    mechanical (shifted n hd hb hc hk a) β s t (state n c a κ t) +
      (∫ x in (0:ℝ)..(1/2), (F x)^2/2) =
      gasTotal c a κ F (t-1) - gasInternal c a κ (t-1) +
        shellStore d (scale c (t-1)) (c*(t-1)) + d.ρs*d.A*(sleeveSpeed d β s t)^2/2 -
        c^2*(t-1)^2*step n/(4*scale c (t-1)) := by
  change mechanical (model n hd hb hc hk a) β s t (sample n c a κ (t-1)) + _ = _
  rw [mechanical, energy, sample_q, sample_h, sample_kinetic, gas_total_value hF]
  simp only [model]
  ring

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_error
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_error_sharp
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_limit
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_total
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_mechanical
