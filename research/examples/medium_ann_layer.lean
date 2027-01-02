import medium_ann_reach

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

variable {K r : ℝ} {x : ℝ → Jet}

theorem rate_velocity (hd : HasDerivAt x (driftR (x r)) r) :
    HasDerivAt (vel x) ((driftR (x r)).2.1 + 2) r := by
  simpa only [mul_one, vel] using (first_rate (second_rate hd)).add
    ((hasDerivAt_id' r).const_mul 2)

theorem profile_at (hr : 0 < r) (hk : 0 < K) (he : (x r).1 = r) (hw : 0 ≤ (x r).2.1)
    (hz : gap (x r) ≠ 0) (hs : 0 < (x r).2.2 - (x r).2.1^2/2)
    (hd : HasDerivAt x (driftR (x r)) r) : Layer K (den K x) (vel x) r := by
  have hb := second_rate (second_rate hd)
  have hW := first_rate (second_rate hd)
  have hR := (hb.sub ((hW.pow 2).div_const 2)).div_const K
  refine ⟨hr,div_pos hs hk,_,_,hR,rate_velocity hd,?_,?_⟩
  · simp only [driftR,spread,rhs,turn,ahead,max_eq_left hw,he,vel,den,Nat.cast_ofNat, Nat.reduceSub,
      pow_one]
    field_simp
    simp only [gap,ahead,max_eq_left hw]
    ring
  · simp only [driftR,spread,rhs,ahead,max_eq_left hw,he,vel,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.rate_velocity
#print axioms Kasumi.FreeBoundary.Medium.Annulus.profile_at
