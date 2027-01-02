import medium_vf_grid

/-! Uniform convergence for the explicit expanding family. The two
pressures use right-endpoint values, while squared radius and its
half-rate are linear in the reference volume coordinate. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
open Set Filter
open scoped Topology

theorem step_zero : Tendsto step atTop (𝓝 0) := by
  have e : step = fun n : ℕ => (1 / ((n:ℝ)+1)) / 2 := by
    funext n
    rw [step, div_div, mul_comm 2]
  rw [e]
  simpa only [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)

/-- At a shared endpoint one may use the first cell ending there. -/
theorem sample_cover (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) :
    ∃ i : Fin (n+1), x ∈ Icc (node i - step n) (node i) := by
  let s := Finset.univ.filter (fun i : Fin (n+1) => x ≤ node i)
  have hn : s.Nonempty :=
    ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [node_last]; exact hx.2⟩⟩
  let i := s.min' hn
  refine ⟨i, ?_, (Finset.mem_filter.mp (s.min'_mem hn)).2⟩
  by_cases hi : 0 < i.val
  · let j : Fin (n+1) := ⟨i.val-1, by omega⟩
    have hj : j < i := show i.val - 1 < i.val by omega
    have he : node j = node i - step n := by
      simp only [node, j, Nat.cast_sub hi, Nat.cast_one]
      ring
    rw [← he]
    exact le_of_not_gt fun h => not_le_of_gt hj
      (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩))
  have hz : i.val = 0 := by omega
  simpa only [node, hz, Nat.cast_zero, zero_add, one_mul, sub_self] using hx.1

theorem sample_linear {n : ℕ} (c a κ t x : ℝ) (i : Fin (n+1)) :
    x / node i * Q (sample n c a κ t) i = 2*x*scale c t ∧
    x / node i * H (sample n c a κ t) i = 2*c*t*x := by
  have hi := (node_pos i).ne'
  simp only [Q, H, sample]
  constructor <;> field_simp <;> ring

variable {d : LoadModel} {c κ : ℝ} (hd : ShellPositive d) (hb : 0 < d.b)
  (hc : 0 < c) (hk : 0 ≤ κ) (a : ℝ)

theorem sample_error_exact {n : ℕ} (t x : ℝ) (i : Fin (n+1)) (hx : x ≤ node i) :
    |pressure (model n hd hb hc hk a) (sample n c a κ t) i - effective c a κ t x| =
      c*(node i - x) / (scale c t)^2 ∧
    |therm (sample n c a κ t) i - invariant c a κ t x / (scale c t)^2| =
      c*(node i - x) / (scale c t)^2 := by
  rw [sample_pressure, sample_therm, effective, effective, sub_sub_sub_cancel_right]
  have he : invariant c a κ t x - invariant c a κ t (node i) = c*(node i-x) := by
    unfold invariant
    ring
  rw [and_self, abs_sub_comm, ← sub_div, he]
  exact abs_of_nonneg (div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hx)) (sq_nonneg _))

theorem sample_error {n : ℕ} (t x : ℝ) (i : Fin (n+1))
    (hx : x ∈ Icc (node i - step n) (node i)) :
    |pressure (model n hd hb hc hk a) (sample n c a κ t) i - effective c a κ t x| ≤
      c*step n ∧
    |therm (sample n c a κ t) i - invariant c a κ t x / (scale c t)^2| ≤ c*step n := by
  obtain ⟨hp,ht⟩ := sample_error_exact hd hb hc hk a t x i hx.2
  rw [hp, ht, and_self]
  have hv : 1 ≤ scale c t := le_add_of_nonneg_right (by positivity)
  exact (div_le_self (mul_nonneg hc.le (sub_nonneg.mpr hx.2)) (one_le_pow₀ hv)).trans
    (mul_le_mul_of_nonneg_left (sub_le_comm.mp hx.1) hc.le)

/-- The bound is attained at the axis at time zero, even for a single cell. -/
theorem sample_error_sharp (n : ℕ) :
    |pressure (model n hd hb hc hk a) (sample n c a κ 0) 0 - effective c a κ 0 0| =
      c*step n ∧
    |therm (sample n c a κ 0) 0 - invariant c a κ 0 0 / (scale c 0)^2| = c*step n := by
  simpa [node, scale] using
    sample_error_exact hd hb hc hk a 0 0 (0 : Fin (n+1)) (node_pos _).le

theorem sample_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t x : ℝ, x ∈ Icc 0 (1/2:ℝ) → ∃ i : Fin (n+1),
      x ∈ Icc (node i - step n) (node i) ∧
      x / node i * Q (sample n c a κ t) i = 2*x*scale c t ∧
      x / node i * H (sample n c a κ t) i = 2*c*t*x ∧
      |pressure (model n hd hb hc hk a) (sample n c a κ t) i - effective c a κ t x| < ε ∧
      |therm (sample n c a κ t) i - invariant c a κ t x / (scale c t)^2| < ε := by
  have h : Tendsto (fun n => c*step n) atTop (𝓝 0) := by
    simpa only [mul_zero] using step_zero.const_mul c
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  intro t x hx
  obtain ⟨i,hi⟩ := sample_cover n hx
  obtain ⟨hq,hh⟩ := sample_linear c a κ t x i
  obtain ⟨hp,ht⟩ := sample_error hd hb hc hk a t x i hi
  exact ⟨i,hi,hq,hh,hp.trans_lt hn,ht.trans_lt hn⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.step_zero
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_cover
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_linear
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_error_exact
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_error
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_error_sharp
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_limit
