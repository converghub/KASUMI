import medium_ann_field

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

def savedB : ℝ := 4146550067298223/18014398509481984
def savedP : ℝ := 7240455821832573/2251799813685248
def savedFace : ℝ := 6478984480153473/18014398509481984
def savedPressure : ℝ := 8838447048135465/1125899906842624

structure RingReading (b p : ℝ) : Prop where
  bracket : b ∈ Icc (230179767857777/10^15) (230179767889777/10^15)
  location : |savedB-b| ≤ 161/10^13
  scale : |savedP-p| ≤ 146/10^12
  radius : |savedFace-face b (5/4)| ≤ 251/10^13
  stress : |savedPressure-p*(5/4)^4| ≤ 355/10^12
  budget : 2*(1/10^6)*rate b (5/4) + (1/10^6)*(3/8+1/2+1/10^6) ≤ 1289/10^9

set_option maxHeartbeats 1700000 in
theorem read_two {b : ℝ} {R V X : ℝ → ℝ} (h : RingResolved 2 b R V)
    (hc : RingChart 2 b R V X) : RingReading b (wallP 2 b R) := by
  obtain ⟨hx,hx',hs,hs'⟩ := box_two h hc 1 (by constructor <;> norm_num)
  have h1 := hc.finish
  norm_num [slip,ratio] at h1
  rw [h1] at hx hx' hs hs'
  norm_num [xl,xu,sl,su,tailK,ratio,tailP] at hx hx' hs hs'
  have hr := (h.eqs _ (right_mem_Icc.mpr h.width.le)).2.1
  have hp : wallP 2 b R = (5/4)*(R b)^2/2 := by norm_num [wallP,tailK,ratio,tailP]
  have hlo : 2835228520210788/10^15 < 5/4*R b := by linarith
  have lo := pow_le_pow_left₀ (by norm_num) hlo.le 2
  have hi := pow_le_pow_left₀ (by positivity) hs'.le 2
  have hb : 0 < b := by linarith
  have h2 := pow_le_pow_left₀ hb.le hx'.le 2
  constructor
  · constructor <;> linarith
  · rw [abs_le,savedB]; constructor <;> linarith
  · rw [abs_le,savedP,hp]; constructor <;> linarith
  · rw [abs_le,savedFace,face]; constructor <;> linarith
  · rw [abs_le,savedPressure,hp]; constructor <;> linarith
  · rw [rate]; linarith

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.read_two
