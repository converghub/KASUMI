import medium_acc_reach

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def den (K : ℝ) (x : ℝ → Jet) (r : ℝ) := ((x r).2.2 - (x r).2.1^2/2)/K
def vel (x : ℝ → Jet) (r : ℝ) := (x r).2.1 + 2*r

variable {K r : ℝ} {x : ℝ → Jet}

theorem sound (hk : 0 < K) (hw : 0 ≤ (x r).2.1) :
    K * den K x r = gap (x r) + (x r).2.1 ^ 2 := by
  rw [den,mul_div_cancel₀ _ hk.ne',gap,ahead,max_eq_left hw]
  ring

theorem rate_velocity (hd : HasDerivAt x (rhs (x r)) r) :
    HasDerivAt (vel x) ((rhs (x r)).2.1 + 2) r := by
  simpa only [mul_one, vel] using (first_rate (second_rate hd)).add
    ((hasDerivAt_id' r).const_mul 2)

theorem profile_at (hk : 0 < K) (he : (x r).1 = r) (hw : 0 ≤ (x r).2.1)
    (hz : gap (x r) ≠ 0) (hs : 0 < (x r).2.2 - (x r).2.1^2/2)
    (hd : HasDerivAt x (rhs (x r)) r) : LayerAt K (den K x) (vel x) r := by
  have hb := second_rate (second_rate hd)
  have hW := first_rate (second_rate hd)
  have hR := (hb.sub ((hW.pow 2).div_const 2)).div_const K
  refine ⟨div_pos hs hk,_,_,hR,rate_velocity hd,?_,?_⟩
  · simp only [rhs,turn,ahead,max_eq_left hw,he,vel,den,Nat.cast_ofNat, Nat.reduceSub,
      pow_one]
    field_simp
    simp only [gap,ahead,max_eq_left hw]
    ring
  · simp only [rhs,ahead,max_eq_left hw,he,vel,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring


end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.sound
#print axioms Kasumi.FreeBoundary.Medium.Driven.rate_velocity
#print axioms Kasumi.FreeBoundary.Medium.Driven.profile_at
