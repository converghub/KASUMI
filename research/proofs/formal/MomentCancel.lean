import MomentPrimitive

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def polySum (S : Train a) (D : Jet) (k : ℕ) := testSum S.points (fun p => taylor D p k a.hi)

theorem poly_succ (S : Train a) (D : Jet) (k : ℕ) :
    polySum S D (k+1)=polySum S D k + D (k+1) a.hi*
      negatives (relocated S.points a.hi) (k+1) := by
  unfold polySum
  simp only [taylor,test_add,test_scale,same_polynomial,mixedPower,pow_zero,one_mul]

variable (hp : Pair N S T)
include hp
theorem cancel_poly (D : Jet) (hk : k<N) : polySum S D k=polySum T D k := by
  induction k with
  | zero => simp [polySum,taylor,test_constant,hp.left,hp.right]
  | succ k ih => rw [poly_succ,poly_succ,ih (by omega),shifted_match hp _ _ hk]

theorem final_poly (D : Jet) (hn : 0<N) :
    polySum S D N-polySum T D N=D N a.hi*orientation S T N := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ht := shifted_sign hp a.hi
  rw [poly_succ,poly_succ,cancel_poly hp D (by omega),orientation,←ht]
  ring

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.poly_succ
#print axioms Kasumi.Buried.Moment.cancel_poly
#print axioms Kasumi.Buried.Moment.final_poly
