import OpticShift

/-! Evenness and periodicity reduce the cycle to a reflected path. A rough mass bound suffices for finite degree selection. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

theorem minus (N k : ℕ) (r : ℤ) : weightAt N k (-r)=weightAt N k r := by
  induction k generalizing r with
  | zero => simp [initial,hit]
  | succ k ih =>
    rw [twice,twice,show -r-1=-(r+1) by ring,show -r+1=-(r-1) by ring,ih,ih,ih]
    ring

theorem periodic (N k : ℕ) (r : ℤ) :
    weightAt N k (r+↑(2*N:ℕ))=weightAt N k r := by
  induction k generalizing r with
  | zero => simp [initial,hit]
  | succ k ih =>
    rw [twice,twice,show r+↑(2*N:ℕ)-1=r-1+↑(2*N:ℕ) by ring,
      show r+↑(2*N:ℕ)+1=r+1+↑(2*N:ℕ) by ring,ih,ih,ih]

theorem mirror (N k : ℕ) :
    weightAt N k ((N:ℤ)+1)=weightAt N k ((N:ℤ)-1) := by
  rw [show (N:ℤ)+1= -((N:ℤ)-1)+↑(2*N:ℕ) by omega,periodic,minus]

theorem home (N : ℕ) : weightAt N 0 0=2*N := by simp [initial,hit]

theorem silent (hi : 0< i) (hh : i≤N) : weightAt N 0 i=0 := by
  have ht : (0:ℤ)< i := by exact_mod_cast hi
  rw [initial,hit,if_neg (fun h => (not_le.mpr (by omega : (i:ℤ)<↑(2*N:ℕ)))
    (Int.le_of_dvd ht h))]

theorem crude (N k : ℕ) (r : ℤ) : weightAt N k r≤2*N*4^k := by
  induction k generalizing r with
  | zero => rw [initial,hit];split <;> simp
  | succ k ih =>
    rw [twice,pow_succ]
    linarith only [ih (r-1),ih r,ih (r+1)]

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.minus
#print axioms Kasumi.Buried.Moment.Higher.Optic.periodic
#print axioms Kasumi.Buried.Moment.Higher.Optic.mirror
#print axioms Kasumi.Buried.Moment.Higher.Optic.home
#print axioms Kasumi.Buried.Moment.Higher.Optic.silent
#print axioms Kasumi.Buried.Moment.Higher.Optic.crude
