import BalancedMinimum

/-! For every convex differentiable cost, each row separately lies above the corresponding equal-mean cosine spectrum. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem row_energy (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b)
    (hf : Regular F f) (hg : Regular G g) (h : Monotone f) (h' : Monotone g) :
    value b N F G≤energy S T F G :=
  minimum hn hp hb hd hm hf hg (fun _ _ _ hs ht => add_nonneg (positive hs h) (positive ht h'))

theorem regular_zero : Regular (fun _ => 0) (fun _ => 0) := fun _ => hasStrictDerivAt_const _ _

theorem both_rows (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b)
    (hf : Regular F f) (h : Monotone f) :
    testSum (ringTrain b N 0).points F≤testSum S.points F ∧
    testSum (ringTrain b N Real.pi).points F≤testSum T.points F := by
  have hl := row_energy hn hp hb hd hm hf regular_zero h monotone_const
  have hu := row_energy hn hp hb hd hm regular_zero hf monotone_const h
  simpa only [value,energy,test_constant,mul_zero,add_zero,zero_add] using And.intro hl hu

theorem squares (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b) :
    powers (ringTrain b N 0).points 2≤powers S.points 2 ∧
    powers (ringTrain b N Real.pi).points 2≤powers T.points 2 :=
  both_rows hn hp hb hd hm regular_quad (fun _ _ h => mul_le_mul_of_nonneg_left h (by norm_num))

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.row_energy
#print axioms Kasumi.Buried.Moment.Balanced.regular_zero
#print axioms Kasumi.Buried.Moment.Balanced.both_rows
#print axioms Kasumi.Buried.Moment.Balanced.squares
