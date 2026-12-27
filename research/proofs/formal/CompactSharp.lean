import CompactTail

/-! The constant is the exact least global Lipschitz constant on the full compact coordinate. The high-pressure derivative forces it. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

theorem zero_deriv (hn : 0<N) :
    HasDerivAt (fun x : ℝ => 4*(N:ℝ)/result x N) (-slope0 (R:=ℝ) N) 0 := by
  have hh := (shaped hn).diff 0 le_rfl
  have hu : D N 0=4*N := by rw [D,at_zero,entry_zero]
  have he : D1 N 0=4*N*slope0 N := by rw [D1,at_zero,linear hn]
  have hi := (hasDerivAt_const (0:ℝ) (4*(N:ℝ))).div hh ((shaped hn).forward 0 le_rfl).ne'
  rw [hu,he] at hi
  convert hi using 1
  · ext x;rw [expanded]
  field_simp;ring

theorem right_sign {f : ℝ → ℝ} (h : HasDerivAt f x 0)
    (he : ∀ t, 0<t → f t≤f 0) : x≤0 := by
  apply le_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp : 0<u := hu
  rw [zero_add,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (he u hp))

theorem least (hn : 0<N) (r : ℝ) :
    (∀ x y : ℝ, 0≤x → x≤y → 4*N/result x N-4*N/result y N ≤
      r*(1/(1+lens N*x)-1/(1+lens N*y))) ↔ slope0 (R:=ℝ) N/lens N≤r := by
  have hc := lens_pos N
  constructor
  · intro he
    have hh := (hasDerivAt_const (0:ℝ) (1:ℝ)).div
      (((hasDerivAt_id' (0:ℝ)).const_mul (lens N)).const_add 1) (by norm_num)
    have ht := right_sign ((hh.const_mul r).sub (zero_deriv hn))
      (fun t h => by linarith only [he 0 t le_rfl h.le])
    rw [div_le_iff₀ hc]
    norm_num at ht
    linarith only [ht]
  intro hr x y hx hy
  apply (envelope hn hx hy).trans
  exact mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hc.le))))

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.zero_deriv
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.right_sign
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.least
