import CompactDerivative

/-! The coefficient ratio test yields log concavity of both the finite series and its derivatives by pairing all terms. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

def Ultra (f : ℕ → ℝ) := ∀ i j, i≤j → f i*tilt f j≤tilt f i*f j

theorem shift_ultra (h : Ultra f) : Ultra (tilt f) := by
  intro i j hij
  have he := mul_le_mul_of_nonneg_left (h (i+1) (j+1) (by omega))
    (by positivity : 0≤((i:ℝ)+1)*((j:ℝ)+1))
  unfold tilt at *
  convert he using 1 <;> ring

theorem mass_pair (h : Ultra f) (hx : 0≤x) (i j : ℕ) :
    (i:ℝ)*(f i*x^i)*(tilt f j*x^j)+(tilt f i*x^i)*((j:ℝ)*(f j*x^j)) ≥
    (i:ℝ)*(tilt f i*x^i)*(f j*x^j)+(f i*x^i)*((j:ℝ)*(tilt f j*x^j)) := by
  rcases le_total i j with he|he
  · have hn : (i:ℝ)≤j := by exact_mod_cast he
    have hs := mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (h i j he)))
      (pow_nonneg hx (i+j))
    rw [pow_add] at hs
    linarith only [hs]
  have hn : (j:ℝ)≤ i := by exact_mod_cast he
  have hs := mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (h j i he)))
    (pow_nonneg hx (i+j))
  rw [pow_add] at hs
  linarith only [hs]

theorem scatter (h : Ultra f) (hx : 0≤x) (N : ℕ) :
    series N f x * (∑ j∈Finset.range (N+1), (j:ℝ)*(tilt f j*x^j)) ≤
    series N (tilt f) x * (∑ j∈Finset.range (N+1), (j:ℝ)*(f j*x^j)) := by
  have he := Finset.sum_le_sum (s:=Finset.range (N+1)) fun i _ =>
    Finset.sum_le_sum (s:=Finset.range (N+1)) fun j _ => mass_pair h hx i j
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul] at he
  unfold series
  linarith only [he]

theorem concave (h : Ultra f) (ht : End N f) (hx : 0≤x) :
    series N f x*series N (tilt (tilt f)) x ≤ (series N (tilt f) x)^2 := by
  rcases hx.eq_or_lt with he|he
  · rw [←he,at_zero,at_zero,at_zero]
    have hs := h 0 1 (by decide)
    simpa only [tilt,Nat.cast_zero,zero_add,one_mul,pow_two] using hs
  have hs := scatter h he.le N
  rw [←scaled_sum ht,←scaled_sum (vanish ht)] at hs
  apply le_of_mul_le_mul_left _ he
  linarith only [hs]

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.shift_ultra
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.mass_pair
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.scatter
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.concave
