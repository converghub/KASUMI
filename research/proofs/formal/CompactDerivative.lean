import TransferScale

/-! Finite nonnegative series and derivatives, with a common truncation length. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

def tilt (f : ℕ → ℝ) (j : ℕ) := ((j:ℝ)+1)*f (j+1)
def series (N : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  ∑ i∈Finset.range (N+1),f i*x^i
def End (N : ℕ) (f : ℕ → ℝ) := ∀ i, N< i → f i=0

theorem vanish (h : End N f) : End N (tilt f) := by
  intro i hi
  rw [tilt,h _ (by omega),mul_zero]

theorem step (h : End N f) (x : ℝ) :
    HasDerivAt (series N f) (series N (tilt f) x) x := by
  have he : series N (tilt f) x =
      ∑ i∈Finset.range (N+1), f i*((i:ℝ)*x^(i-1)*1) := by
    rw [series,Finset.sum_range_succ,tilt,h _ (by omega),mul_zero,zero_mul,add_zero,
      Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tilt,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel];ring
  rw [he]
  exact HasDerivAt.sum (fun i _ => (((hasDerivAt_id' x).pow i).const_mul (f i)))

theorem scaled_sum (h : End N f) (x : ℝ) :
    x*series N (tilt f) x = ∑ i∈Finset.range (N+1),(i:ℝ)*(f i*x^i) := by
  rw [series,Finset.sum_range_succ,tilt,h _ (by omega),mul_zero,zero_mul,add_zero,
      Finset.sum_range_succ',Nat.cast_zero,zero_mul,add_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tilt,Nat.cast_add,Nat.cast_one];ring

theorem at_zero (N : ℕ) (f : ℕ → ℝ) : series N f 0=f 0 := by
  rw [series,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _)),
    pow_zero,mul_one]
  intro j _ h; rw [zero_pow h,mul_zero]

theorem positive_series (hf : ∀ i, 0≤f i) (h : 0<f 0) (N : ℕ) (hx : 0≤x) :
    0<series N f x :=
  Finset.sum_pos' (fun i _ => mul_nonneg (hf i) (pow_nonneg hx i))
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),by rwa [pow_zero,mul_one]⟩

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.vanish
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.step
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.scaled_sum
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.at_zero
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.positive_series
