import MomentCosine

/-! The integral of the absolute CDF discrepancy is exactly the excess of the common mean. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open intervalIntegral

def ringCDF (b : Range) (N : ℕ) := cdf (ringTrain b N 0) (ringTrain b N Real.pi) N
def cost (S T : Train a) (b : Range) (N : ℕ) :=
  ∫ s in a.lo..a.hi, |ringCDF b N s - cdf S T N s|

variable (hn : 2≤N) (hp : Pair N S T) (hg : inverse T < inverse S)
    (hl : b.lo=a.lo) (hb : b.lo < b.hi) (hh : b.hi≤a.hi)
    (hm : |lastGap N S T|=amplitude b N)
include hn hp hg hl hb hh hm

theorem dominates (s : ℝ) :
    cdf S T N s ≤ ringCDF b N s := by
  unfold ringCDF cdf
  rw [oriented hn hp hg.le,hm,cosine_oriented hb hn]
  exact div_le_div_of_nonneg_right (stochastic hn hp hg.le hl hb hh (.inl hm.le) s).2
    (cosine_mass hb hn).le

omit hp hg hm in
theorem ring_area :
    (∫ s in a.lo..a.hi, ringCDF b N s)=a.hi-midpoint b := by
  rw [←cosine_mean b hn 0]
  exact cdf_area hn (widen (b:=a) (pair_ring b hn) hl.ge hh) (ring_larger hb hn)

theorem transport_exact :
    cost S T b N=mean S-midpoint b := by
  have hr : Continuous (ringCDF b N) := cdf_cont ..
  have he : ∀ s, |ringCDF b N s-cdf S T N s|=ringCDF b N s-cdf S T N s :=
    fun s => abs_of_nonneg (sub_nonneg.mpr (dominates hn hp hg hl hb hh hm s))
  simp_rw [cost,he]
  rw [integral_sub (hr.intervalIntegrable _ _) ((cdf_cont S T N).intervalIntegrable _ _),
    ring_area hn hl hb hh,cdf_area hn hp hg]
  ring

theorem mean_ge : midpoint b ≤ mean S := by
  rw [←sub_nonneg,← transport_exact hn hp hg hl hb hh hm]
  exact integral_nonneg a.valid (fun s _ => abs_nonneg _)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.dominates
#print axioms Kasumi.Buried.Moment.ring_area
#print axioms Kasumi.Buried.Moment.transport_exact
#print axioms Kasumi.Buried.Moment.mean_ge
