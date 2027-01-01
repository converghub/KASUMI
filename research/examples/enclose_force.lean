import reaction_feedback

/-!
At a fixed trial row speed, the argument of both endpoints of the
secant shifts by the same amount.  The linear spring belongs to the
error energy.  Only the cubic remainder and the change in the damping
coefficient need to enter the perturbing force.
-/
noncomputable section
namespace Kasumi.Reaction

namespace Law

theorem secant_error (l : Law) (h z : ℝ) {x s δ : ℝ} (hx : l.q = 0 ∨ |x-s| ≤ δ) :
    |l.secant x (x+h*z) - l.secant s (s+h*z) - l.k*(x-s)| ≤
      3*l.q*(max |s| |s+h*z|+δ)^2*δ := by
  rcases hx with hq|hd
  · simp only [secant,hq,zero_mul,mul_zero,zero_div,add_zero]
    rw [show l.k * (x + (x+h*z)) / 2 - l.k * (s + (s+h*z)) / 2 - l.k*(x-s) = 0
      by ring,abs_zero]
  let y := x+h*z
  let t := s+h*z
  let M := max |s| |t| + δ
  have hδ := (abs_nonneg _).trans hd
  have hs : |s| ≤ M := le_add_of_le_of_nonneg (le_max_left _ _) hδ
  have ht : |t| ≤ M := le_add_of_le_of_nonneg (le_max_right _ _) hδ
  have hm := (abs_nonneg _).trans hs
  have hx : |x| ≤ M := by
    unfold M
    linarith only [abs_sub_abs_le_abs_sub x s,hd,le_max_left |s| |t|]
  have hy : |y| ≤ M := by
    have hy' : |y-t| ≤ δ := by simpa [y,t] using hd
    unfold M
    linarith only [abs_sub_abs_le_abs_sub y t,hy',le_max_right |s| |t|]
  let P := (x+y)*(x+y+(s+t)) + 2*(s^2+t^2)
  have hp : |P| ≤ 12*M^2 := by
    have ha := (abs_add_le x y).trans (add_le_add hx hy)
    have hb := (abs_add_le s t).trans (add_le_add hs ht)
    have hc := (abs_add_le (x+y) (s+t)).trans (add_le_add ha hb)
    have hu : |s^2+t^2| ≤ M^2+M^2 := by
      rw [abs_of_nonneg (by positivity)]
      simpa only [sq_abs] using add_le_add (pow_le_pow_left₀ (abs_nonneg _) hs 2)
        (pow_le_pow_left₀ (abs_nonneg _) ht 2)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (add_le_add (mul_le_mul ha hc (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    exact le_of_eq (by ring)
  have he : l.secant x y - l.secant s t - l.k*(x-s) = l.q * P * (x-s) / 4 := by
    unfold secant P t y
    ring
  rw [he,abs_div,abs_mul,abs_mul,abs_of_nonneg l.fourth,
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have hq := l.fourth
  refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hp hq)
    hd (abs_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  exact le_of_eq (by unfold M t; ring)

end Law

namespace Coupling

variable {I R C : Type} [Fintype C] (a : Coupling I R C) {lo θ hi : C → ℝ}

def dampingRadius (lo hi φ : C → ℝ) (j : R) :=
  max |((a.hot lo).law j).d - ((a.hot φ).law j).d|
    |((a.hot hi).law j).d - ((a.hot φ).law j).d|

theorem damping_error (φ : C → ℝ) (hl : lo ≤ θ) (hu : θ ≤ hi) (j : R) :
    |((a.hot θ).law j).d - ((a.hot φ).law j).d| ≤ a.dampingRadius lo hi φ j := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_sub_right (a.damping_mono hu j) _).trans
      ((le_abs_self _).trans (le_max_right _ _))
  · refine (sub_le_sub_left (a.damping_mono hl j) _).trans ?_
    rw [← neg_sub]
    exact (neg_le_abs _).trans (le_max_left _ _)

/-- The trial damping may use a rounded temperature outside the
enclosure of the exact temperature.  No strain information is needed
on a row with zero quartic coefficient. -/
theorem force_error (φ : C → ℝ) (hl : lo ≤ θ) (hu : θ ≤ hi)
    (j : R) (h z : ℝ) {x s δ : ℝ} (hx : (a.g.law j).q = 0 ∨ |x-s| ≤ δ) :
    |((a.hot θ).law j).force h x z - ((a.hot φ).law j).force h s z -
      (a.g.law j).k*(x-s)| ≤
      3*(a.g.law j).q*(max |s| |s+h*z|+δ)^2*δ + |z| * a.dampingRadius lo hi φ j := by
  have he : ((a.hot θ).law j).force h x z - ((a.hot φ).law j).force h s z -
      (a.g.law j).k*(x-s) =
      ((a.g.law j).secant x (x+h*z) - (a.g.law j).secant s (s+h*z) -
        (a.g.law j).k*(x-s)) + z*(((a.hot θ).law j).d - ((a.hot φ).law j).d) := by
    simp only [Law.force,Law.load,Law.secant,hot]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((a.g.law j).secant_error h z hx) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (a.damping_error φ hl hu j) (abs_nonneg _)

end Coupling
end Kasumi.Reaction
end
#print axioms Kasumi.Reaction.Law.secant_error
#print axioms Kasumi.Reaction.Coupling.damping_error
#print axioms Kasumi.Reaction.Coupling.force_error
