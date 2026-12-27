import MomentLeading
import MomentPolynomial

/-! Radial first variation about either extreme node depends on a single signed Nth derivative. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def outward (D : Jet) (x p : ℝ) := -(p-x)*D 1 p

def speedSum (a : Range) (N : ℕ) (D : Jet) (x : ℝ) :=
  testSum (ringTrain a N 0).points (outward D x)-
  testSum (ringTrain a N Real.pi).points (outward D x)

theorem knot_sum {ys : List ℝ} {p : ℝ[X]}
    (hy : ∀ z∈ys, z≠x → D 1 z=p.eval z) :
    testSum ys (outward D x) = -testSum ys (fun z => ((X-C x)*p).eval z) := by
  rw [←neg_one_mul,←test_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  rw [outward,eval_mul,eval_sub,eval_X,eval_C]
  by_cases he : z=x
  · simp [he]
  rw [hy z hz he]
  ring

theorem differential (h : Smooth a (N+1) D) (hn : 2≤N)
    (hl : a.lo ≤ b.lo) (hb : b.lo < b.hi) (hh : b.hi ≤ a.hi)
    (hx : x=b.lo ∨ x=b.hi) :
    ∃ z, Admits a z ∧ speedSum b N D x=N*amplitude b N*D N z := by
  obtain ⟨hu,hb',hk⟩ := knot_data hb hn hx
  obtain ⟨p,hp,he⟩ := samples (D 1) hu (by omega)
  obtain ⟨z,hz,hd⟩ := leading h hn p _ hp hu (fun z hs =>
    ⟨⟨hl.trans (hb' z hs).1,(hb' z hs).2.trans hh⟩,he z hs⟩)
  refine ⟨z,hz,?_⟩
  have hm := test_polynomial (pair_ring b hn) _ (pinned p hp x).1
  rw [(pinned p hp x).2,hd] at hm
  have hc := cosine_oriented hb hn
  unfold orientation at hc
  rw [speedSum,knot_sum (p:=p) (fun z hv hne => he z (hk z (List.mem_append_left _ hv) hne)),
    knot_sum (p:=p) (fun z hv hne => he z (hk z (List.mem_append_right _ hv) hne)),←hc]
  linarith only [hm]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.knot_sum
#print axioms Kasumi.Buried.Moment.differential
