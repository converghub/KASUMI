import BalancedRows

/-! At a common free stationary point the vector with entries 1/(p−q) annihilates all N signed moment gradients and the common-mean gradient. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

def Inside (a : Range) (r : Coords N) := ∀ j, r j ∈ Ioo a.lo a.hi
def displacement (r : Coords N) (q : ℝ) : Coords N := fun i => 1/(r i-q)

variable (hi : Inside a r)
include hi

theorem along (w : Coords N) (f d : ℝ → ℝ) :
    Stationary.differential a w r f (d ∘ r)=weighted w (fun p => f p*d p) r := by
  rw [Stationary.differential,ContinuousLinearMap.sum_apply,weighted]
  apply Finset.sum_congr rfl
  intro j _
  simp [Stationary.tangent,hi j,mul_assoc]

theorem shift (w : Coords N) (f : ℝ → ℝ) :
    Stationary.differential a w r f (fun _ => 1)=weighted w f r := by
  simpa only [mul_one,Function.comp_def] using along hi w f (fun _ => 1)

theorem along_free (w : Coords N) (f : ℝ → ℝ) (q : ℝ) :
    Stationary.differential a w r f (displacement r q)=
      weighted w (fun p => f p/(p-q)) r := by
  simpa only [mul_one_div] using along hi w f (fun p => 1/(p-q))

variable (us : row r true=S.points) (ut : row r false=T.points)
include us ut

theorem works (f g : ℝ → ℝ) (q : ℝ) :
    directional a r f g (displacement r q) = force S q f+force T q g := by
  rw [directional,ContinuousLinearMap.add_apply,along_free hi,along_free hi,
    masked,masked,us,ut,force,force]

theorem silent (hp : Pair N S T) (hs : Free S q) (ht : Free T q) (i : Option (Fin N)) :
    gradient a r i (displacement r q)=0 := by
  cases i with
  | none =>
    rw [gradient,along_free hi,masked,us]
    exact hs.cancel
  | some k =>
    rw [gradient,along_free hi,signed_sum,us,ut]
    simp only [derivativePower,mul_div_assoc,test_scale]
    have hv := preserved hp hs ht k.isLt.le
    unfold force at hv
    rw [hv,sub_self]

theorem parallel (hp : Pair N S T) (k : Fin N) :
    gradient a r (some k) (fun _ => 1)=0 := by
  rw [gradient,shift hi,signed_sum,us,ut]
  rw [show derivativePower k=(fun p : ℝ => ((k.val:ℝ)+1)*p^k.val) from rfl,test_scale,test_scale]
  have hv := hp.matches' k (Nat.le_sub_one_of_lt k.isLt)
  unfold powers at hv
  rw [hv,sub_self]

omit us ut in
theorem normal : gradient a r none (fun _ => 1)=N := by
  rw [gradient,shift hi,masked,test_constant,count_row,mul_one]

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.along
#print axioms Kasumi.Buried.Moment.Balanced.shift
#print axioms Kasumi.Buried.Moment.Balanced.along_free
#print axioms Kasumi.Buried.Moment.Balanced.works
#print axioms Kasumi.Buried.Moment.Balanced.silent
#print axioms Kasumi.Buried.Moment.Balanced.parallel
#print axioms Kasumi.Buried.Moment.Balanced.normal
