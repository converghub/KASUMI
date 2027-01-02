import medium_vf_gas_energy
import medium_vf_grid_limit

/-! Exact energy defects for the sampled expanding gas. The internal energy
uses right endpoints. Radial kinetic energy excludes the massless wall and
the axial integral is carried unchanged. All quantities are per radian and
unit axial length. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial

variable (n : ℕ) {d : LoadModel} {c κ : ℝ} (hd : ShellPositive d) (hb : 0 < d.b)
  (hc : 0 < c) (hk : 0 ≤ κ) {F : ℝ → ℝ}

theorem sample_moment :
    (∑ i : Fin (n+1), step n * node i) = 1/8 + step n/4 := by
  let G : Row n := fun i => (node i)^2/2 + step n * node i/2
  have he (i : Fin (n+1)) : step n * node i = jump G i := by
    cases i using Fin.cases <;> simp [jump, G, node] <;> ring
  simp_rw [he, telescope]
  simp only [G, node_last]
  ring

theorem sample_inside (hc : 0 < c) (a κ t : ℝ) :
    inside (sample n c a κ t) = gasInternal c a κ t - c*step n/(4*scale c t) := by
  have he (i : Fin (n+1)) : internal (sample n c a κ t) i =
      (step n * (a + 4*κ*c^2*t^3/3) - c * (step n * node i)) / scale c t := by
    rw [internal, sample_v]
    simp only [K, sample, invariant]
    have hv := (scale_pos hc t).ne'
    have hs := (step_pos n).ne'
    field_simp
    ring
  have hw : (∑ _ : Fin (n+1), step n) = 1/2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    exact node_last n
  simp only [inside, he, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hw, ← Finset.mul_sum, sample_moment, gas_internal_value]
  ring

theorem sample_kinetic (a t : ℝ) :
    (∑ i, kinetic (model n hd hb hc hk a) (sample n c a κ t) i) =
      c^2*t^2/8 / scale c t - c^2*t^2*step n/(4*scale c t) := by
  let f : Row n := fun i => c^2*t^2 / scale c t * (step n * node i)
  have he (i : Fin (n+1)) : kinetic (model n hd hb hc hk a) (sample n c a κ t) i =
      f i - if i = Fin.last n then f i else 0 := by
    by_cases hi : i = Fin.last n
    · subst i
      rw [kinetic, (model n hd hb hc hk a).wall, if_pos rfl, sub_self, zero_mul, zero_div]
    have hm : (model n hd hb hc hk a).m i = step n := if_neg hi
    rw [kinetic, hm, if_neg hi, sub_zero]
    have hv := (scale_pos hc t).ne'
    have hx := (node_pos i).ne'
    simp only [H, Q, sample, f]
    field_simp
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [f, node_last]
  rw [← Finset.mul_sum, sample_moment]
  ring

/-- The time-dependent defects add to a constant, including for one cell. -/
theorem sample_total (hF : Continuous F) (a t : ℝ) :
    inside (sample n c a κ t) + (∑ i, kinetic (model n hd hb hc hk a) (sample n c a κ t) i) +
      (∫ x in (0:ℝ)..(1/2), (F x)^2/2) = gasTotal c a κ F t - c*step n/4 := by
  rw [sample_inside n hc, sample_kinetic, gas_total_value hF]
  have he : c*step n/(4*scale c t) + c^2*t^2*step n/(4*scale c t) = c*step n/4 := by
    have hv := (scale_pos hc t).ne'
    field_simp
    unfold scale
    ring
  linarith only [he]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_moment
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_inside
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_kinetic
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_total
