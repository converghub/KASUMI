import BalancedSecant

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

open intervalIntegral

def AdmissibleTest (N : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ {a : Range} {S T : Train a}, Pair N S T → 0<orientation S T N →
    ∀ q t, t∈Icc (0:ℝ) 1 → aggregate g q T.points t≤aggregate g q S.points t

theorem signed (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hv : AdmissibleTest N g) : Nondecreasing N f (fun p => -f p) := by
  intro a S T hp ho q hs ht
  rw [force_neg,←sub_eq_add_neg,sub_nonneg,←integrate_force hf hg hs,←integrate_force hf hg ht]
  exact integral_mono_on zero_le_one ((aggregate_cont hg q _).intervalIntegrable _ _)
    ((aggregate_cont hg q _).intervalIntegrable _ _) (hv hp ho q)

theorem energy_diff (S T : Train a) (f : ℝ → ℝ) :
    energy S T f (fun p => -f p) = testSum S.points f-testSum T.points f := by
  rw [energy,sub_eq_add_neg,←neg_one_mul (testSum T.points f),←test_scale]
  simp only [neg_one_mul]

theorem compare (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b)
    (hF : Regular F f) (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hv : AdmissibleTest N g) :
    testSum (ringTrain b N 0).points F-testSum (ringTrain b N Real.pi).points F ≤
      testSum S.points F-testSum T.points F := by
  have he := minimum hn hp hb hd hm hF
    (show Regular (fun z => -F z) (fun z => -f z) from fun z => (hF z).neg)
    (signed hf hg hv)
  rwa [value,energy_diff,energy_diff] at he

theorem strict_hinge (s : ℝ) (hn : 2≤N) :
    Regular (hinge s N) (fun z => -N*hinge s (N-1) z) := by
  intro p
  apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall fun z => hinge_smooth s z hn)
  unfold hinge;fun_prop

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.signed
#print axioms Kasumi.Buried.Moment.Balanced.energy_diff
#print axioms Kasumi.Buried.Moment.Balanced.compare
#print axioms Kasumi.Buried.Moment.Balanced.strict_hinge
