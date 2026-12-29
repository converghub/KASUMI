import ImpactQuadraticPath
import Mathlib.Algebra.QuadraticDiscriminant

/-! One univariate equation of degree at most two per ordered triple. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}


def roots (a b c : ℝ) : Finset ℝ :=
  if a = 0 then if b = 0 then ∅ else {-c/b}
  else if 0 ≤ discrim a b c then
    {(-b+Real.sqrt (discrim a b c))/(2*a),(-b-Real.sqrt (discrim a b c))/(2*a)}
  else ∅

theorem root_iff {a b c : ℝ} (h : a = 0 → b ≠ 0) :
    u ∈ roots a b c ↔ a*(u*u)+b*u+c=0 := by
  unfold roots
  split
  · rename_i ha
    rw [if_neg (h ha),Finset.mem_singleton,eq_div_iff (h ha),ha]
    constructor <;> intro h' <;> linarith
  rename_i ha
  split
  · rename_i hd
    rw [quadratic_eq_zero_iff ha (Real.mul_self_sqrt hd).symm,Finset.mem_insert,Finset.mem_singleton]
  rename_i hd
  rw [quadratic_eq_zero_iff_discrim_eq_sq ha]
  exact iff_of_false (by simp) (fun he => hd (he.symm ▸ sq_nonneg _))

theorem at_most_two (a b c : ℝ) : (roots a b c).card ≤ 2 := by
  unfold roots
  split_ifs <;> try simp
  exact (Finset.card_insert_le _ _).trans (by simp)

def pa (z : Row) (s : Quote) := -z.k/2*normSq s
def pb (z : Row) (r s : Quote) := z.d + gx z r*s.1 + gy z r*s.2
def pc (z : Row) (r : Quote) := eval z 0 r

theorem polynomial (z : Row) :
    eval z u (affine r s u) = pa z s * (u*u) + pb z r s * u + pc z r := by
  simp only [eval,affine,normSq,pa,pb,pc,gx,gy]
  ring

theorem nonconstant {z : Row} (hd : z.d ≠ 0) (hk : 0 < z.k)
    (h : pa z s = 0) : pb z r s ≠ 0 := by
  have hq := (mul_eq_zero.mp h).resolve_left
    (show -z.k/2 ≠ 0 from div_ne_zero (neg_ne_zero.mpr hk.ne') (by norm_num))
  change normSq s = 0 at hq
  unfold normSq at hq
  have h1 : s.1 = 0 := by nlinarith [sq_nonneg s.2]
  have h2 : s.2 = 0 := by nlinarith [sq_nonneg s.1]
  simpa [pb,h1,h2] using hd

def candidates (z y g : Row) : Finset ℝ :=
  let r := path z y g 0
  let s := path z y g 1 - r
  roots (pa z s) (pb z r s) (pc z r)

theorem candidate_iff {z y g : Row} (hd : z.d ≠ 0) (hk : 0 < z.k) :
    u ∈ candidates z y g ↔ eval z u (path z y g u) = 0 := by
  rw [path_affine,polynomial]
  exact root_iff (nonconstant hd hk)

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.root_iff
#print axioms Kasumi.Impact.Envelope.Quadratic.at_most_two
#print axioms Kasumi.Impact.Envelope.Quadratic.polynomial
#print axioms Kasumi.Impact.Envelope.Quadratic.nonconstant
#print axioms Kasumi.Impact.Envelope.Quadratic.candidate_iff
