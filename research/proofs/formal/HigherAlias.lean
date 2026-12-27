import HigherRoot

/-! The entire sparse high-order response coefficient is a nonnegative filtered binomial sum. No transcendental sensor evaluation is necessary. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

open Complex (I)
open Real (pi)
variable {j i : ℕ} {z₀ : ℂ} {m : ℤ}

def aliasIndex (N k i : ℕ) := (N:ℤ)+i-k
def mask (N k i : ℕ) :=
  if ((2*N:ℕ):ℤ) ∣ aliasIndex N k i then (2*N)*(2*k).choose i else 0
def coefficient (N k : ℕ) := ∑ i∈Finset.range (2*k+1), mask N k i
def atom (N k : ℕ) (z : ℂ) := z^N * (2+z+z⁻¹)^k

theorem unpack (N k : ℕ) (h : z₀≠0) :
    atom N k z₀=∑ i∈Finset.range (2*k+1), z₀^(aliasIndex N k i)*((2*k).choose i:ℂ) := by
  have he : 2+z₀+z₀⁻¹=(z₀+1)^2/z₀ := by field_simp;ring
  rw [atom,he,div_pow,←pow_mul,add_pow,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aliasIndex,zpow_sub₀ h,zpow_add₀ h,zpow_natCast,zpow_natCast,zpow_natCast,one_pow]
  ring

theorem select (hn : 0<N) (k i : ℕ) :
    ∑ j∈Finset.range (2*N), node N j^(aliasIndex N k i)*((2*k).choose i:ℂ)=
      (mask N k i:ℂ) := by
  rw [←Finset.sum_mul,frequency hn,mask]
  split <;> simp

theorem average (hn : 0<N) (k : ℕ) :
    ∑ j∈Finset.range (2*N), atom N k (node N j)=(coefficient N k:ℂ) := by
  simp only [fun j => unpack N k (node_ne N j)]
  rw [Finset.sum_comm,coefficient,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => select hn k i

theorem positive_coefficient (hn : 0<N) (hk : N≤k) : 0<coefficient N k := by
  unfold coefficient
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  have hg : aliasIndex N k (k-N)=0 := by unfold aliasIndex; omega
  refine ⟨k-N,Finset.mem_range.mpr (by omega),?_⟩
  rw [mask,hg,if_pos (dvd_zero _)]
  exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.unpack
#print axioms Kasumi.Buried.Moment.Higher.select
#print axioms Kasumi.Buried.Moment.Higher.average
#print axioms Kasumi.Buried.Moment.Higher.positive_coefficient
