import HigherAdaptive

/-! All natural powers about any origin at or below the pressure floor are probes, regardless of the order of the history. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

def power (N k : ℕ) (o : ℝ) : Jet := fun i p =>
  ((-1:ℝ)^N*(-1:ℝ)^i * (k.choose i:ℝ))*(p-o)^(k-i)

theorem power_zero (N k : ℕ) (o : ℝ) :
    power N k o 0=fun x => (-1:ℝ)^N*(x-o)^k := by
  funext x;simp [power]

theorem power_smooth (a : Range) (N k : ℕ) (o : ℝ) :
    Smooth a (N+2) (power N k o) := by
  refine ⟨fun i _ => ?_,fun i _ x _ => ?_⟩
  · unfold power;fun_prop
  have hc : ((k.choose (i+1)):ℝ)*((i:ℝ)+1) = (k.choose i:ℝ)*((k-i:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq k i
  have hv := (((hasDerivAt_id' x).sub_const o).pow (k-i)).const_mul
    ((-1:ℝ)^N*(-1:ℝ)^i * (k.choose i:ℝ))
  simp only [power,pow_succ,Nat.sub_sub]
  convert hv using 1
  simp only [Nat.sub_sub,mul_one]
  linear_combination (-1:ℝ)^N*(-1:ℝ)^i*(x-o)^(k-(i+1))*hc

theorem sensor (N k : ℕ) {o : ℝ} (ho : o≤a.lo) :
    Probe a N (power N k o) := by
  refine ⟨⟨power_smooth _ _ _ _,fun x hx => ?_⟩,fun x hx => ?_⟩
  · have hx' := sub_nonneg.mpr (ho.trans hx.1)
    rw [power,←mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
    positivity
  have hx' := sub_nonneg.mpr (ho.trans hx.1)
  rw [power,pow_succ,←mul_assoc,←mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,neg_one_mul,neg_mul]
  exact neg_nonpos.mpr (by positivity)

theorem power_response (N k : ℕ) (o : ℝ) (S T : Train a) :
    diff (power N k o) S T=(-1:ℝ)^N*Sparse.contrast o k S T := by
  rw [diff,power_zero,test_scale,test_scale,←mul_sub]
  rfl

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.power_zero
#print axioms Kasumi.Buried.Moment.Higher.power_smooth
#print axioms Kasumi.Buried.Moment.Higher.sensor
#print axioms Kasumi.Buried.Moment.Higher.power_response
