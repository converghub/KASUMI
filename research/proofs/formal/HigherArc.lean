import HigherDominance

/-! For each sensor the set of admissible cosine pairs is a closed initial interval. No assumption of a strictly increasing response or simple root is needed. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

theorem curve_cont (h : Response a N D) :
    ContinuousOn (arc a N D) (Icc a.lo a.hi) := by
  have hh (φ : ℝ) : ContinuousOn
      (fun v => testSum (ringTrain (chart a v) N φ).points (D 0)) (Icc a.lo a.hi) := by
    simp only [ringTrain,grid_sum]
    apply continuousOn_finset_sum
    intro j _
    have hw : ContinuousOn (fun v => midpoint (chart a v)+
        (-span (chart a v))*Real.cos (theta N φ j)) (Icc a.lo a.hi) := by
      simp only [chart,midpoint,span];fun_prop
    apply (h.smooth.cont 0 (by omega)).comp hw
    intro v hv
    have hz := on_grid (chart a v) _ (Real.neg_one_le_cos (theta N φ j)) (Real.cos_le_one _)
    exact ⟨hz.1,hz.2.trans (sub hv)⟩
  exact (hh 0).sub (hh Real.pi)

def affordable (a : Range) (N : ℕ) (D : Jet) (e : ℝ) :=
  Icc a.lo a.hi ∩ {v | arc a N D v≤2*e}
def limit (a : Range) (N : ℕ) (D : Jet) (e : ℝ) := sSup (affordable a N D e)

variable {e : ℝ}

theorem ample (hn : 2≤N) (he : 0≤e) (D : Jet) : a.lo∈affordable a N D e := by
  refine ⟨left _,?_⟩
  simp only [mem_setOf_eq,bare hn]
  positivity

theorem maximum (h : Response a N D) (hn : 2≤N) (he : 0≤e) :
    IsGreatest (affordable a N D e) (limit a N D e) := by
  have hb : IsClosed (affordable a N D e) :=
    (curve_cont h).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=2*e))
  exact hb.isGreatest_csSup ⟨_,ample hn he D⟩
    (bddAbove_Icc.mono inter_subset_left)

theorem below (h : Response a N D) (hn : 2≤N) (he : 0≤e) (hv : Admits a v) :
    arc a N D v≤2*e ↔ v≤limit a N D e := by
  have hh := maximum h hn he
  exact ⟨fun h₁ => hh.2 ⟨hv,h₁⟩,fun h₁ => (segment h hn hv hh.1.1 h₁).trans hh.1.2⟩

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.curve_cont
#print axioms Kasumi.Buried.Moment.Higher.ample
#print axioms Kasumi.Buried.Moment.Higher.maximum
#print axioms Kasumi.Buried.Moment.Higher.below
