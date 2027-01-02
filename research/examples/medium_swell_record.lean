import medium_swell_sample
import medium_swell_channels

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

/-- Terminal heat data rounded to millionths, in the same order as the
passive measurements followed by the irreversible shock entry. -/
def sampleLoss : Fin 4 → ℝ := ![1801/1000000,9473/1000000,3063/1000000,3498/1000000]
def sampleRadius : Fin 4 → ℝ := ![221172/1000000,267555/1000000,172613/1000000,320827/1000000]

theorem sample_channel_error {x : ℝ → State Ocean} (hx : OrdinaryMotion (swell 2) 0 0 2 x) :
    (∀ i, |(x 2).2.2.1 i - sampleLoss i| ≤ sampleRadius i) ∧
    |(x 2).2.2.2.1 - 3617/1000000| ≤ 246383/1000000 ∧
    ∃ i, 1/17500000 ≤ |(x 2).2.2.1 i - sampleLoss i| := by
  have ht : (2:ℝ) ∈ Icc 0 2 := by norm_num
  obtain ⟨hp,hs⟩ := five_bounds hx ht
  refine ⟨fun i => ?_,?_,?_⟩
  · have h := hp i
    fin_cases i <;> norm_num [mem_Icc,incident,share,sampleLoss,sampleRadius,abs_le] at h ⊢ <;>
      constructor <;> linarith only [h.1,h.2]
  · norm_num [mem_Icc,incident,abs_le] at hs ⊢
    constructor <;> linarith only [hs.1,hs.2]
  · by_contra! h
    have ha : -(1/17500000) < (x 2).2.2.1 0 - 1801/1000000 := (abs_lt.mp (h 0)).1
    have hb : -(1/17500000) < (x 2).2.2.1 1 - 9473/1000000 := (abs_lt.mp (h 1)).1
    have hc : (x 2).2.2.1 2 - 3063/1000000 < 1/17500000 := (abs_lt.mp (h 2)).2
    have hd : (x 2).2.2.1 3 - 3498/1000000 < 1/17500000 := (abs_lt.mp (h 3)).2
    linarith only [ha,hb,hc,hd,channel_check hx ht]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.sample_channel_error
