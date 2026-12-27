import BalancedTest
import BalancedEquality

/-! At the same first and Nth differences, the normalized Peano measure of the centred cosine pair is minimal in convex order. This theorem is the integrated CDF inequality at every threshold. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem nonflat (hn : 2≤N) (hp : Pair N S T) (ho : 0<orientation S T N) :
    a.lo<a.hi := by
  obtain ⟨p,hp',hl⟩ := nonconstant_pair hp.left hp.right ((signed_equiv hn hp).1.mp ho)
  exact hl.trans_le ((List.mem_append.mp hp').elim (S.valid p) (T.valid p)).2

theorem hinge_affine (s q : ℝ) (ht : 0<t) (p : ℝ) (k : ℕ) :
    hinge s k (affine q t p)=t^k*hinge ((s-q)/t+q) k p := by
  have he : s-affine q t p=t*((s-q)/t+q-p) := by
    unfold affine;field_simp;ring
  rw [hinge,hinge,he,←mul_pow,mul_max_of_nonneg _ _ ht.le,mul_zero]

def hinge_second (s : ℝ) (N : ℕ) (p : ℝ) := ((N:ℝ)+1)*N*hinge s (N-1) p

theorem hinge_test (s : ℝ) (hn : 2≤N) : AdmissibleTest N (hinge_second s N) := by
  intro a S T hp ho q t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simp only [aggregate,segment,affine,zero_mul,add_zero,test_constant,hp.left,hp.right,le_refl]
  have hg := (signed_equiv hn hp).1.mp ho
  have he := density_nonneg (nonflat hn hp ho) hn hp hg.le ((s-q)/t+q)
  rw [truncated,sub_nonneg] at he
  simp only [aggregate,segment,hinge_second,hinge_affine _ _ h,test_scale]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)

theorem integrated_order (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b) (s : ℝ) :
    truncated (ringTrain b N 0) (ringTrain b N Real.pi) (N+1) s≤
      truncated S T (N+1) s := by
  apply compare hn hp hb hd hm (strict_hinge s (by omega : 2≤N+1)) _ _ (hinge_test s hn)
  · intro z
    have h := (hinge_smooth s z hn).const_mul (-((N:ℝ)+1))
    rw [Nat.add_sub_cancel,Nat.cast_succ]
    convert h using 1
    unfold hinge_second;ring
  · unfold hinge_second hinge;fun_prop

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.nonflat
#print axioms Kasumi.Buried.Moment.Balanced.hinge_affine
#print axioms Kasumi.Buried.Moment.Balanced.hinge_test
#print axioms Kasumi.Buried.Moment.Balanced.integrated_order
