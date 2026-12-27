import HigherCutoff

/-! The exact alias coefficient is an antipodal binomial mass. Two half-steps give a nonnegative three-point update. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

def hit (N : ℕ) (r : ℤ) : ℕ := if ((2*N:ℕ):ℤ) ∣ r then 2*N else 0

def massAt (N k : ℕ) (r : ℤ) : ℕ :=
  ∑ i∈Finset.range (k+1), k.choose i * hit N (r+i)
def weightAt (N k : ℕ) (r : ℤ) : ℕ := massAt N (2*k) (r-k)

theorem target (N k : ℕ) : weightAt N k N=coefficient N k := by
  rw [weightAt,massAt,coefficient]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hit,mask,aliasIndex,show (N:ℤ)-k+i=N+i-k by ring]
  split <;> simp [mul_comm]

theorem initial (N : ℕ) (r : ℤ) : weightAt N 0 r=hit N r := by
  simp [weightAt,massAt]

theorem one_step (N k : ℕ) (r : ℤ) :
    massAt N (k+1) r=massAt N k r+massAt N k (r+1) := by
  rw [massAt,massAt,massAt,Finset.sum_range_succ' _ (k+1)]
  simp only [Nat.choose_succ_succ',Nat.cast_add,Nat.cast_one,Nat.cast_zero,
    Nat.choose_zero_right,one_mul,add_mul,Finset.sum_add_distrib,add_zero]
  have he : ∑ i∈Finset.range (k+1),k.choose (i+1)*hit N (r+(i+1)) =
      ∑ i∈Finset.range k,k.choose (i+1)*hit N (r+(i+1)) := by
    rw [Finset.sum_range_succ,Nat.choose_succ_self,zero_mul,add_zero]
  rw [he,Finset.sum_range_succ' (fun i => k.choose i*hit N (r+i)) k]
  have hh (i : ℕ) : r+((i:ℤ)+1)=r+1+i := by ring
  simp only [Nat.cast_add,Nat.cast_one,hh,Nat.cast_zero,add_zero,Nat.choose_zero_right,one_mul]
  ring

theorem twice (N k : ℕ) (r : ℤ) :
    weightAt N (k+1) r=weightAt N k (r-1)+2*weightAt N k r+weightAt N k (r+1) := by
  simp only [weightAt,Nat.cast_add,Nat.cast_one,show 2*(k+1)=2*k+1+1 by omega,
    one_step N (2*k+1),one_step N (2*k)]
  rw [show r-((k:ℤ)+1)=r-1-k by ring,show r-1-k+1=r-k by ring,
    show r-k+1=r+1-k by ring];ring

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.target
#print axioms Kasumi.Buried.Moment.Higher.Optic.initial
#print axioms Kasumi.Buried.Moment.Higher.Optic.one_step
#print axioms Kasumi.Buried.Moment.Higher.Optic.twice
