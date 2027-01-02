import medium_fb_energy

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} (S : Model n) {z : Phase n} {x : ℝ → Phase n} {t : ℝ}

/-- The artificial volume term controls the large-radius regime even
if the command changes sign. It is not part of the physical energy. -/
def size (z : Phase n) := energy S z + (q z + 2*S.d.L)/2

def speedFactor := 1 + 1/(S.d.ρl * S.d.L)

theorem size_pos (hz : z ∈ admissible n) : 0 < size S z := by
  have hl := S.good.hL
  have hq : 0 < q z := q_pos hz _
  exact add_pos_of_nonneg_of_pos (lower S hz).1 (by positivity)

theorem speed_pos : 0 < speedFactor S := by
  have hl := S.good.hL
  have hr := S.good.hl
  unfold speedFactor
  positivity

theorem wall_speed (hz : z ∈ admissible n) :
    |h z| ≤ speedFactor S * size S z := by
  have hl := S.good.hL
  have hr := S.good.hl
  have hq : 0 < q z := q_pos hz _
  have hm := mass_pos S hz
  have h0 : 0 < S.d.ρl * S.d.L := mul_pos hr hl
  have hy : |h z| ≤ loadMass S.d (q z)*h z^2/2 + 1/(2*loadMass S.d (q z)) := by
    have hs := sq_nonneg (loadMass S.d (q z) * |h z| - 1)
    rw [sub_sq,mul_pow,sq_abs] at hs
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs]
  have hi : 1/(2*loadMass S.d (q z)) ≤ 1/(S.d.ρl*S.d.L) * ((q z+2*S.d.L)/2) := by
    have he := (div_le_iff₀ (show 0 < q z+2*S.d.L by positivity)).mp
      (shell_inertia S.good hq)
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [he]
  have h1 : energy S z ≤ size S z := le_add_of_nonneg_right (by positivity)
  have h2 : (q z+2*S.d.L)/2 ≤ size S z := le_add_of_nonneg_left (lower S hz).1
  rw [speedFactor,add_mul,one_mul]
  exact hy.trans (add_le_add ((lower S hz).2.1.trans h1)
    (hi.trans (mul_le_mul_of_nonneg_left h2 (by positivity))))

variable {u : Phase n} {T : ℝ}

theorem clock (hu : u.1 = 0) (hx : Path (flow S) (admissible n) u T x)
    (ht : t ∈ Icc 0 T) : (x t).1 = t := by
  have hr := trace_affine (f := fun r => (x r).1) (c := 1) ht
    (fun r hr => first_rate (hx.2 r hr).2)
  simpa only [hx.1,hu,zero_add,mul_one] using hr

theorem entropy (hx : Path (flow S) (admissible n) u T x)
    (ht : t ∈ Icc 0 T) (i : Fin (n+1)) : K u i ≤ K (x t) i := by
  have hd (r) (hr : r ∈ Icc 0 T) := K_rate S (hx.2 r hr).2 i
  have m : MonotoneOn (fun r => K (x r) i) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
      (fun _ _ => mul_nonneg (S.bulk i) (sq_nonneg _))
  simpa only [hx.1] using m (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

theorem size_rate (hz : x t ∈ admissible n) (hx : HasDerivAt x (flow S (x t)) t) :
    HasDerivAt (fun r => size S (x r)) ((1-S.p (x t).1)*h (x t) - loss S (x t)) t := by
  refine ((energy_rate S hz hx).add
    (((Q_rate S hx (Fin.last n)).add_const (2*S.d.L)).div_const 2)).congr_deriv ?_
  unfold h
  ring

theorem growth {L : ℝ} (hu : u.1 = 0) (hx : Path (flow S) (admissible n) u T x)
    (hp : ∀ r ∈ Icc 0 T, |1-S.p r| ≤ L) (ht : t ∈ Icc 0 T) :
    size S (x t) ≤ size S u * Real.exp ((L * speedFactor S)*t) := by
  let C := L * speedFactor S
  let g := fun r => size S (x r) * Real.exp (-(C*r))
  have hg (r) (hr : r ∈ Icc 0 T) : ∃ a, HasDerivAt g a r ∧ a ≤ 0 := by
    obtain ⟨hz,hd⟩ := hx.2 r hr
    have hf := size_rate S hz hd
    rw [clock S hu hx hr] at hf
    refine ⟨_,hf.mul (((hasDerivAt_id' r).const_mul C).neg.exp),?_⟩
    have ha : (1-S.p r)*h (x r) - loss S (x r) ≤ C * size S (x r) := by
      refine (sub_le_self _ (heat_nonneg S hz).2).trans ((le_abs_self _).trans ?_)
      rw [abs_mul]
      unfold C
      rw [mul_assoc]
      exact mul_le_mul (hp r hr) (wall_speed S hz) (abs_nonneg _)
        ((abs_nonneg _).trans (hp r hr))
    nlinarith only [mul_le_mul_of_nonneg_right ha (Real.exp_pos (-(C*r))).le]
  choose! a ha hs using hg
  have hm : AntitoneOn g (Icc 0 T) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun r hr => (ha r hr).continuousAt.continuousWithinAt)
    (fun r hr => (ha r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => hs r (interior_subset hr))
  have he := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [g,hx.1,mul_zero,neg_zero,Real.exp_zero,mul_one,Real.exp_neg,← div_eq_mul_inv,div_one] at he
  exact (div_le_iff₀ (Real.exp_pos _)).mp he

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.size_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.speed_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.wall_speed
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.clock
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.entropy
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.size_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.growth
