import CubicWindowOptimal

/-! Three readings have exact first and second power sums. The unknown third mean equals a known offset plus the product of the three entries. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

def reach {K : Type} [_root_.Field K] [LinearOrder K] (d : K) := min (2*d) (1/2)
def amount {K : Type} [_root_.Field K] (h : K) := h*(1-h)/8
def radius {K : Type} [_root_.Field K] [LinearOrder K] (d : K) := amount (reach d)
def pairSum {K : Type} [_root_.Field K] (a b : K) := (a^2-b)/2
def offset {K : Type} [_root_.Field K] (a b : K) := a^3/3-a*pairSum a b
def value {K : Type} [_root_.Field K] (a b u : K) := u^3-a*u^2+pairSum a b*u
def gradient {K : Type} [_root_.Field K] (a b u : K) := 3*u^2-2*a*u+pairSum a b

theorem cost_narrow (hd : d≤1/4) : radius d=d*(1-2*d)/4 := by
  rw [radius,reach,min_eq_left (by linarith only [hd]),amount]
  ring

theorem cost_wide (hd : 1/4≤d) : radius d=1/32 := by
  rw [radius,reach,min_eq_right (by linarith only [hd])]
  norm_num [amount]

theorem reach_bounds (hd : 0≤d) : 0≤reach d ∧ reach d≤1/2 ∧ reach d≤2*d := by
  exact ⟨le_min (by positivity) (by norm_num),min_le_right ..,min_le_left ..⟩

theorem amount_mono (ht : t≤u) (hu : u≤1/2) : amount t≤amount u := by
  unfold amount
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0≤1-t-u by linarith only [ht,hu])]

theorem cost_mono (hd : d≤h) : radius d≤radius h :=
  amount_mono (min_le_min (by linarith only [hd]) le_rfl) (min_le_right ..)

theorem cost_nonneg (hd : 0≤d) : 0≤radius d := by
  simpa [cost_narrow (show (0:ℝ)≤1/4 by norm_num)] using cost_mono hd

theorem cost_step (hd : d≤1/4) (hw : t≤2*d) :
    t*(1-t)/4≤2*radius d := by
  rw [cost_narrow hd]
  linarith only [mul_nonneg (sub_nonneg.mpr hw)
    (show 0≤1-t-2*d by linarith only [hw,hd])]

theorem symmetric_two (l t r : ℝ) :
    pairSum (l+t+r) (l^2+t^2+r^2)=l*t+l*r+t*r := by
  unfold pairSum
  ring

theorem mean_identity (l t r : ℝ) :
    (l^3+t^3+r^3)/3=offset (l+t+r) (l^2+t^2+r^2)+l*t*r := by
  rw [offset,symmetric_two]
  ring

theorem value_identity (l t r v : ℝ) :
    value (l+t+r) (l^2+t^2+r^2) v=l*t*r+(v-l)*(v-t)*(v-r) := by
  rw [value,symmetric_two]
  ring

theorem gradient_identity (l t r v : ℝ) :
    gradient (l+t+r) (l^2+t^2+r^2) v=
      (v-l)*(v-t)+(v-l)*(v-r)+(v-t)*(v-r) := by
  rw [gradient,symmetric_two]
  ring

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.cost_narrow
#print axioms Kasumi.Buried.Moment.Higher.Median.cost_wide
#print axioms Kasumi.Buried.Moment.Higher.Median.reach_bounds
#print axioms Kasumi.Buried.Moment.Higher.Median.amount_mono
#print axioms Kasumi.Buried.Moment.Higher.Median.cost_mono
#print axioms Kasumi.Buried.Moment.Higher.Median.cost_nonneg
#print axioms Kasumi.Buried.Moment.Higher.Median.cost_step
#print axioms Kasumi.Buried.Moment.Higher.Median.symmetric_two
#print axioms Kasumi.Buried.Moment.Higher.Median.mean_identity
#print axioms Kasumi.Buried.Moment.Higher.Median.value_identity
#print axioms Kasumi.Buried.Moment.Higher.Median.gradient_identity
