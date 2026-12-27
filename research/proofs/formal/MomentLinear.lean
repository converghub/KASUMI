import MomentPairs

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def join (D E : Jet) (r s : ℝ) : Jet := fun i x => r*D i x + s*E i x

theorem join_chain (hd : Chain a N D) (he : Chain a N E) (r s : ℝ) :
    Chain a N (join D E r s) := by
  intro i hi x hx
  have hh := ((hd i hi x hx).const_mul r).add ((he i hi x hx).const_mul s)
  change HasStrictDerivAt (fun y => r*D i y+s*E i y)
    (-((i:ℝ)+1)*(r*D (i+1) x+s*E (i+1) x)) x
  convert hh using 1
  ring

theorem join_diff (D E : Jet) (r s : ℝ) (S T : Train a) :
    diff (join D E r s) S T=r*diff D S T+s*diff E S T := by
  unfold diff join
  simp only [test_add,test_scale]
  ring

theorem join_ring (a : Range) (N : ℕ) (D E : Jet) (r s : ℝ) :
    extremum a N (join D E r s)=r*extremum a N D+s*extremum a N E :=
  join_diff D E r s _ _

theorem anti_sum {r : ℝ} (hr : 0≤r)
    (hf : StrictAntiOn (D k) (Ioo a.lo a.hi)) (hg : StrictAntiOn (E k) (Ioo a.lo a.hi)) :
    StrictAntiOn (join D E 1 r k) (Ioo a.lo a.hi) := by
  intro x hx y hy hxy
  simp only [join,one_mul]
  exact add_lt_add_of_lt_of_le (hf hx hy hxy) (mul_le_mul_of_nonneg_left (hg hx hy hxy).le hr)

theorem shrink (hd : Chain a N D) (hl : a.lo ≤ b.lo) (hh : b.hi ≤ a.hi) : Chain b N D :=
  fun i h x hx => hd i h x ⟨hl.trans hx.1,hx.2.trans hh⟩

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.join_chain
#print axioms Kasumi.Buried.Moment.join_diff
#print axioms Kasumi.Buried.Moment.join_ring
#print axioms Kasumi.Buried.Moment.anti_sum
#print axioms Kasumi.Buried.Moment.shrink
