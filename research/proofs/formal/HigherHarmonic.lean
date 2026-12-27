import HigherAlias
import HigherPhase

/-! The response of every power, not just the first missing one, has an exact integer coefficient on the cosine pair. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

open Complex (I)
open Real (pi)
variable {j i : ℕ} {z₀ : ℂ} {m : ℤ}

def energy (N k : ℕ) (φ : ℝ) :=
  ∑ j∈Finset.range N, wave k (theta N φ j)

theorem halves (hn : 0<N) (k j r : ℕ) :
    atom N k (node N (2*j+r)) =
      (-1:ℂ)^N*(-1:ℂ)^r*(wave k (theta N (r*Real.pi) j):ℂ) := by
  rw [atom,node_to_N hn,response,pow_add,pow_mul,wave]
  push_cast
  norm_num

theorem closed (hn : 0<N) (k : ℕ) :
    (-1:ℝ)^N*(energy N k 0-energy N k Real.pi)=coefficient N k := by
  apply Complex.ofReal_injective
  simp only [energy,Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_neg,Complex.ofReal_one]
  rw [←average hn k,split]
  have he (j : ℕ) : atom N k (node N (2*j)) =
      (-1:ℂ)^N*(wave k (theta N 0 j):ℂ) := by
    simpa using halves hn k j 0
  have ho (j : ℕ) : atom N k (node N (2*j+1)) =
      -((-1:ℂ)^N)*(wave k (theta N Real.pi j):ℂ) := by
    simpa using halves hn k j 1
  simp only [he,ho,←Finset.mul_sum]
  ring

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.halves
#print axioms Kasumi.Buried.Moment.Higher.closed
