import MedianEdge

/-! Order on one side suffices. Reflection exchanges the two endpoints and recovers the original mean by adding back the known lower moments. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

def upperRule {K : Type} [_root_.Field K] [LinearOrder K] (a b d v : K) :=
  offset a b+floorEnd a b (v+d)+radius d
def lowerRule {K : Type} [_root_.Field K] [LinearOrder K] (a b d v : K) :=
  1-a+b-upperRule (3-a) (3-2*a+b) d (1-v)

theorem upper_safe (hl : 0≤l) (h₁ : l≤t) (h₂ : t≤r) (hr : r≤1) (hu : d≤1/4)
    (ht : |t-v|≤d) (hg : gradient (l+t+r) (l^2+t^2+r^2) (v+d)≤0) :
    |(l^3+t^3+r^3)/3-upperRule (l+t+r) (l^2+t^2+r^2) d v|≤radius d := by
  obtain ⟨h₃,h₄⟩ := abs_le.mp ht
  obtain ⟨hp,hq⟩ := product_interval hl h₁ (by linarith only [h₄]) (endpoint_length h₁ h₂ hg) hr
  have hb := hq.trans (cost_step hu (by linarith only [h₃]))
  rw [mean_identity,upperRule,abs_le]
  constructor <;> linarith only [hp,hb]

theorem gradient_flip (a b x : ℝ) :
    gradient (3-a) (3-2*a+b) (1-x)=gradient a b x := by
  unfold gradient pairSum
  ring

theorem lower_safe (hl : 0≤l) (h₁ : l≤t) (h₂ : t≤r) (hr : r≤1) (hu : d≤1/4)
    (ht : |t-v|≤d) (hg : gradient (l+t+r) (l^2+t^2+r^2) (v-d)≤0) :
    |(l^3+t^3+r^3)/3-lowerRule (l+t+r) (l^2+t^2+r^2) d v|≤radius d := by
  have h₃ : |(1-t)-(1-v)|≤d := by
    rw [show (1-t)-(1-v)=v-t by ring,abs_sub_comm]
    exact ht
  have ha : 1-r+(1-t)+(1-l)=3-(l+t+r) := by ring
  have hb : (1-r)^2+(1-t)^2+(1-l)^2=3-2*(l+t+r)+(l^2+t^2+r^2) := by ring
  have hv := upper_safe (sub_nonneg.mpr hr) (sub_le_sub_left h₂ 1) (sub_le_sub_left h₁ 1)
    (sub_le_self 1 hl) hu h₃ (by rw [ha,hb,show 1-v+d=1-(v-d) by ring,gradient_flip];exact hg)
  rw [ha,hb] at hv
  rw [lowerRule,←abs_neg]
  convert hv using 2
  ring

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.upper_safe
#print axioms Kasumi.Buried.Moment.Higher.Median.gradient_flip
#print axioms Kasumi.Buried.Moment.Higher.Median.lower_safe
