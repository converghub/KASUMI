import medium_fb_global
import medium_fb_sample
import medium_fb_pulse

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} {a T t : ℝ} {x : ℝ → Phase n}

def reserve (a : ℝ) := a^2 / (2*(1+a))

def stored (a : ℝ) (z : Phase n) := excess (standard n a) (V (seed n)) z

theorem stored_bound (hx : Path (flow (standard n a)) (admissible n) (seed n) T x)
    (ht : t ∈ Icc 0 T) :
    (q (x t) - 1)^2 ≤ 2 * stored a (x t) * q (x t) := by
  have he := displacement_bound (standard n a) (V (seed n)) (hx.2 t ht).1
    (fun i => (seed_k n i).symm.le.trans (entropy _ hx ht i)) Finset.univ
  have hv : (∑ i, V (x t) i) = q (x t) / 2 := by simp only [V,← Finset.sum_div,telescope,q]
  rw [hv,seed_sum] at he
  unfold stored
  linarith only [he]

theorem stored_rate (hx : Path (flow (standard n a)) (admissible n) (seed n) T x)
    (ht : t ∈ Icc 0 T) : HasDerivAt (fun r => stored a (x r))
      (-(a*pulse t)*h (x t) - loss (standard n a) (x t)) t := by
  obtain ⟨hz,hd⟩ := hx.2 t ht
  have he := energy_rate (standard n a) hz hd
  rw [clock _ (by rfl) hx ht] at he
  refine (((he.add ((Q_rate _ hd (Fin.last n)).div_const 2)).sub_const
    (2 * ∑ i, V (seed n) i))).congr_deriv ?_
  rw [show (standard n a).p t = 1 + a * pulse t from rfl]
  unfold h
  ring

/-- A time integral of radial dissipation can be included without
deteriorating the pulse estimate. -/
theorem response (ha : -1 < a) (hT : 1/2 ≤ T)
    (hx : Path (flow (standard n a)) (admissible n) (seed n) T x)
    {w : ℝ → ℝ} (hw : w 0 = 0) (hn : ∀ r ∈ Icc 0 T, 0 ≤ w r)
    (hd : ∀ r ∈ Icc 0 T, HasDerivAt w (loss (standard n a) (x r)) r)
    (ht : t ∈ Icc 0 T) :
    stored a (x t) + w t ≤ reserve a ∧
    (1+a)*(q (x t) - 1)^2 ≤ a^2*q (x t) := by
  let r := fun u => q (x u)
  let e := fun u => stored a (x u) + w u
  have hq (u) (hu : u ∈ Icc 0 T) : HasDerivAt r (2 * h (x u)) u :=
    Q_rate (standard n a) (hx.2 u hu).2 (Fin.last n)
  have hp (u) (hu : u ∈ Icc 0 T) : 0 < r u := q_pos (hx.2 u hu).1 _
  have he : e 0 = 0 := by simp only [e,stored,hx.1,seed_rest,hw,add_zero]
  have hb (u) (hu : u ∈ Icc 0 T) : (r u - 1)^2 ≤ 2 * e u * r u := by
    refine (stored_bound hx hu).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hn u hu)) zero_le_two) (hp u hu).le
  have hw' (u) (hu : u ∈ Icc 0 T) : ∃ b, HasDerivAt
      (fun v => 2*e v + pulse v*(a*r v)) b u ∧ b ≤ deriv pulse u * (a*r u) := by
    have hf := (pulse_derivative u).differentiableAt.hasDerivAt
    refine ⟨_,(((stored_rate hx hu).add (hd u hu)).const_mul 2).add
      (hf.mul ((hq u hu).const_mul a)), le_of_eq ?_⟩
    ring
  obtain ⟨_,h1,h2⟩ := pulse_bound (q := r) (e := e) (f := pulse) ha
    (show 1/2 ∈ Icc (0:ℝ) T from ⟨by norm_num,hT⟩)
    (fun u _ => (pulse_derivative u).differentiableAt) pulse_initial pulse_peak
    (fun u _ => pulse_range u) (fun _ hu => pulse_up (Ioo_subset_Icc_self hu))
    (fun _ hu => pulse_down hu.1.le) (fun u hu => (hq u hu).continuousAt.continuousWithinAt)
    hp he hb hw' t ht
  refine ⟨?_,h2⟩
  change e t ≤ reserve a
  have h0 : 0 < 1+a := by linarith
  rw [reserve,le_div_iff₀ (by positivity)]
  linarith only [(le_div_iff₀ h0).mp h1]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.stored_bound
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.stored_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.response
