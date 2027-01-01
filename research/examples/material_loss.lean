import material_mass

noncomputable section
namespace Kasumi.FreeBoundary.Material.Pulse
open Coupled hiding elastic
open Set Filter
open scoped Topology

open Real
variable {n t z : ℝ}

/-- No constant multiplying a power of the true body force norm can
bound the corresponding power of the terminal velocity, even in a
prescribed neighbourhood of zero shear. The loads vary with n. -/
theorem loss {r q : ℕ} (hq : q < 2*r) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ n : ℝ, 1 ≤ n ∧ (∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (-2:ℝ) 0, |slope n t z| ≤ ε) ∧
      mass n ≤ ε ∧ C*(mass n)^r < (speed n 1 (-1))^q := by
  let n := max (max 1 (2048/ε)) (C*2048^r+1)
  have hn : 1 ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hp : 0 < n := zero_lt_one.trans_le hn
  have hm : 2048/ε ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hne : 2048 ≤ ε*n := by rw [mul_comm]; exact (div_le_iff₀ he).mp hm
  have hb : C*2048^r < n := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  obtain ⟨h₀,h₁⟩ := integrated hn
  refine ⟨n,hn,?_,h₁.trans ?_,?_⟩
  · intro t ht z hz
    refine (strain_bound hn ht hz).trans ((div_le_iff₀ hp).mpr ?_)
    linarith only [hne,(envelope_bounds hn ht).2]
  · rw [div_le_iff₀ (by positivity : 0 < n^2)]
    exact hne.trans (mul_le_mul_of_nonneg_left (by nlinarith : n ≤ n^2) he.le)
  · have hu : 1/n ≤ speed n 1 (-1) := by
      rw [centre,div_le_div_iff₀ hp (sq_pos_of_pos hp)]
      nlinarith
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ r) hc)
      (lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 1/n) hu q))
    rw [div_pow,div_pow,one_pow,← mul_div_assoc,← pow_mul,div_lt_div_iff₀ (by positivity)
      (by positivity),one_mul]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hb (pow_pos hp q))
      (by rw [mul_comm,← pow_succ]; exact pow_le_pow_right₀ hn hq)

/-- The dimensional factor for a linear estimate can be arbitrarily
large even though the displacement, velocity and strain start at zero. -/
theorem no_linear {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ n : ℝ, 1 ≤ n ∧ (∀ z, shift n 0 z = 0 ∧ speed n 0 z = 0 ∧ slope n 0 z = 0) ∧
      mass n ≤ ε ∧ C * mass n < speed n 1 (-1) := by
  obtain ⟨n,hn,_,hm,hs⟩ := loss (r := 1) (q := 1) (by decide) hc he
  exact ⟨n,hn,initial n,hm,by simpa using hs⟩

end Kasumi.FreeBoundary.Material.Pulse
end
#print axioms Kasumi.FreeBoundary.Material.Pulse.loss
#print axioms Kasumi.FreeBoundary.Material.Pulse.no_linear
