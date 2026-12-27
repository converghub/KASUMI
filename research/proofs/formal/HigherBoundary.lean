import HigherNoise

/-! An arbitrary family of probes with coupled errors has one exact critical pressure interval, valid simultaneously for every target in the class. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {F : ι → Jet} {U : Set (ι → ℝ)} {e : ι → ℝ}

def signal (F : ι → Jet) (T : Train a) := fun i => testSum T.points (F i 0)
def compatible (N : ℕ) (F : ι → Jet) (U : Set (ι → ℝ)) (S T : Train a) :=
  Pair N S T ∧ half (signal F S) (signal F T)∈U
def threshold (a : Range) (N : ℕ) (F : ι → Jet) (v : ℝ) := fun i => arc a N (F i) v/2
def segmentSet (a : Range) (N : ℕ) (F : ι → Jet) (U : Set (ι → ℝ)) :=
  Icc a.lo a.hi ∩ (threshold a N F ⁻¹' U)
def radiusPoint (a : Range) (N : ℕ) (F : ι → Jet) (U : Set (ι → ℝ)) :=
  sSup (segmentSet a N F U)

variable (h : ∀ i, Probe a N (F i)) (hn : 2≤N)
include h hn

theorem half_order (hv : Admits a v) (hw : Admits a w) (hv' : v≤w) (i : ι) :
    |threshold a N F v i|≤|threshold a N F w i| := by
  have q := (h i).toResponse
  simp only [threshold,abs_div,abs_of_nonneg (arc_nonneg q hn hv),
    abs_of_nonneg (arc_nonneg q hn hw)]
  exact div_le_div_of_nonneg_right (segment q hn hv hw hv') (abs_nonneg _)

variable (P : Noise U)
include P

theorem greatest :
    IsGreatest (segmentSet a N F U) (radiusPoint a N F U) := by
  have hq : ContinuousOn (threshold a N F) (Icc a.lo a.hi) :=
    continuousOn_pi.mpr fun i => (curve_cont (h i).toResponse).div_const 2
  have hs : IsClosed (segmentSet a N F U) := hq.preimage_isClosed_of_isClosed isClosed_Icc P.closed
  have hz : threshold a N F a.lo=0 := by funext i;simp [threshold,bare hn]
  exact hs.isGreatest_csSup ⟨_,left a,show threshold a N F a.lo∈U by rw [hz];exact P.silent⟩
    (bddAbove_Icc.mono inter_subset_left)

theorem allowed (hv : Admits a v) :
    threshold a N F v∈U ↔ v≤radiusPoint a N F U := by
  have hh := greatest h hn P
  exact ⟨fun h₁ => hh.2 ⟨hv,h₁⟩,
    fun h₁ => P.solid _ hh.1.2 _ (half_order h hn hv hh.1.1 h₁)⟩

theorem equivalent (ha : a.lo<a.hi) (hp : compatible N F U S T) (hD : Target a N D) :
    |diff D S T| ≤ arc a N D (radiusPoint a N F U) := by
  obtain ⟨v,hv,_,hf,hd⟩ := simultaneous ha hn hp.1
  have hh := greatest h hn P
  apply (hd _ hD).trans
  apply segment hD.toResponse hn hv hh.1.1
  apply (allowed h hn P hv).mp
  refine P.solid _ hp.2 _ (fun i => ?_)
  rw [threshold,half,abs_div,abs_div,abs_of_nonneg (arc_nonneg (h i).toResponse hn hv)]
  exact div_le_div_of_nonneg_right (hf _ (h i)) (abs_nonneg _)

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.half_order
#print axioms Kasumi.Buried.Moment.Higher.greatest
#print axioms Kasumi.Buried.Moment.Higher.allowed
#print axioms Kasumi.Buried.Moment.Higher.equivalent
