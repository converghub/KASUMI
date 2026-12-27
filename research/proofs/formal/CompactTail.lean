import CompactCurve
import CompactLinear

/-! The reciprocal estimate covers both the finite positive interval and the zero-depth endpoint. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

theorem short (hn : 0<N) : lens (R:=ℝ) N≤slope0 N := by
  have h₁ : (1:ℝ)≤N := by exact_mod_cast hn
  rw [←ratio_of_rates]
  apply sub_le_self
  have he : 0≤(N:ℝ)^2-(↑(1:ℕ):ℝ)^2 := sub_nonneg.mpr
    (pow_le_pow_left₀ (by positivity) (by simpa using h₁) 2)
  unfold rate;positivity

theorem slope_ratio (hn : 0<N) :
    D1 N 0/(D N 0*lens N)=slope0 (R:=ℝ) N/lens N := by
  rw [D1,D,at_zero,at_zero,linear hn,entry_zero]
  exact mul_div_mul_left _ _ (by positivity)

theorem envelope (hn : 0<N) (hx : 0≤x) (hxy : x≤y) :
    4*N/result x N-4*N/result y N ≤ slope0 (R:=ℝ) N/lens N*
      (1/(1+lens N*x)-1/(1+lens N*y)) := by
  have he := reciprocal (shaped hn) (lens_pos N) (origin hn) hx hxy
  rw [slope_ratio hn,expanded N x,expanded N y,D,at_zero,entry_zero] at he
  exact he

theorem basic (hn : 0<N) (hx : 0≤x) :
    4*(N:ℝ)*(1+slope0 N*x)≤result x N := by
  have hh : (term N 0:ℝ)=4*N*slope0 N := by
    have he := linear hn
    rw [tilt,Nat.cast_zero,zero_add,one_mul] at he
    exact he
  have he := Finset.single_le_sum
    (f:=fun j => (term N j:ℝ)*x^(j+1))
    (fun j _ => by positivity) (Finset.mem_range.mpr hn)
  dsimp only at he
  rw [hh,pow_one] at he
  rw [result_sum]
  linarith only [he]

theorem unbounded_end (hn : 0<N) (hx : 0≤x) :
    4*N/result x N ≤ slope0 (R:=ℝ) N/lens N*(1/(1+lens N*x)) := by
  have hs := slope_pos N
  have hc := lens_pos N
  have hp : 0<result x N := (expanded N x) ▸ (shaped hn).forward x hx
  have ht := basic hn hx
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (short hn) hx) (by
    positivity : (0:ℝ)≤4*N)
  apply le_trans (b:=1/(1+lens N*x))
  · rw [div_le_div_iff₀ hp (by positivity)]
    linarith only [ht,hh]
  exact le_mul_of_one_le_left (by positivity) ((one_le_div hc).mpr (short hn))

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.short
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.slope_ratio
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.envelope
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.basic
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.unbounded_end
