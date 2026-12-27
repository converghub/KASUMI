import BalancedSpan
import BalancedContraction

/-! A common constrained minimum theorem. It applies to two independent convex costs and to signed costs with the indicated joint derivative inequality. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

def value (b : Range) (N : ℕ) (F G : ℝ → ℝ) :=
  energy (ringTrain b N 0) (ringTrain b N Real.pi) F G

theorem narrow (hn : 2≤N) (hp : Pair N S T) (ho : 0<orientation S T N)
    (hw : (allNodes S T).card≤N+1)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b) :
    S.points.Perm (ringTrain b N 0).points ∧ T.points.Perm (ringTrain b N Real.pi).points := by
  obtain ⟨c,hc,hs,ht⟩ := span_witness hn hp ho hw
  have hu : lastGap N S T=lastGap N (ringTrain c N 0) (ringTrain c N Real.pi) :=
    congrArg₂ (fun x y : ℝ => x-y) ((hs.map (fun z => z^N)).sum_eq) ((ht.map (fun z => z^N)).sum_eq)
  have hv : orientation S T N=amplitude c N :=
    (congrArg (fun v : ℝ => (-1:ℝ)^N*v) hu).trans (cosine_oriented hc hn)
  have he : mean S=midpoint c := by
    rw [←cosine_mean c hn 0,mean,mean,hs.length_eq,powers,powers]
    exact congrArg (fun z : ℝ => z/((ringTrain c N 0).points.length:ℝ))
      (hs.map (fun x => x^1)).sum_eq
  have h := same_range hn (hd.symm.trans hv) (hm.symm.trans he)
  rw [h]
  exact ⟨hs,ht⟩

theorem strict_min (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b)
    (hf : Regular F f) (hg : Regular G g) (hi : Increasing N f g) :
    value b N F G≤energy S T F G := by
  have ho := (cosine_mass hb hn).trans_eq hd.symm
  obtain ⟨A,B,ht,he,hv,hw,hu⟩ := reposition hn hp ho hf hg hi
  obtain ⟨hs,hq⟩ := narrow hn ht (ho.trans_eq he.symm) hw (he.trans hd) (hv.trans hm)
  rw [←show energy A B F G=value b N F G from
    congrArg₂ (fun x y : ℝ => x+y) ((hs.map F).sum_eq) ((hq.map G).sum_eq)]
  exact hu

theorem regular_quad : Regular (fun p => p^2) (fun p => 2*p) := by
  intro p;simpa using hasStrictDerivAt_pow 2 p

theorem perturb (hn : 2≤N) (hv : Nondecreasing N f g) (ht : 0<t) :
    Increasing N (raise f (fun p => 2*p) t) (raise g (fun p => 2*p) t) := by
  intro a U V hp ho q hs hx
  rw [force_raise,force_raise,force_twice hs,force_twice hx,hp.left,hp.right]
  have hN : 0<(N:ℝ) := by positivity
  linarith only [hv hp ho q hs hx,mul_pos ht hN]

theorem minimum (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b)
    (hf : Regular F f) (hg : Regular G g) (hi : Nondecreasing N f g) :
    value b N F G≤energy S T F G := by
  let Q := fun p : ℝ => p^2
  apply sub_nonpos.mp
  apply drop_eps (v:=energy S T Q Q-value b N Q Q)
  intro t ht
  have he := strict_min hn hp hb hd hm (raise_regular hf regular_quad t)
    (raise_regular hg regular_quad t) (perturb hn hi ht)
  unfold value at he ⊢
  rw [energy_raise,energy_raise] at he
  unfold Q
  linarith only [he]

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.narrow
#print axioms Kasumi.Buried.Moment.Balanced.strict_min
#print axioms Kasumi.Buried.Moment.Balanced.regular_quad
#print axioms Kasumi.Buried.Moment.Balanced.perturb
#print axioms Kasumi.Buried.Moment.Balanced.minimum
