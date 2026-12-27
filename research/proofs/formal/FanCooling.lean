import FanPrimitiveRate

/-! Closed-form mean and contrast along the spatially discretized trajectory. The mean is cooled by expansion. The additional exponential in the contrast comes from interphase heat exchange. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

def decay (a : Range) (t : ℝ) := exp (-(2*t+t^2)/BuriedFV.density a)
def exactT (a : Range) (α t : ℝ) :=
  profile (initialMean a α*thin t) (startGap a*thin t*decay a t)
def exactCell (a : Range) (D B z α t : ℝ) := row a D B z t (exactT a α t)
def damping (a : Range) (t : ℝ) := thin t + 2*span t/BuriedFV.density a
def admissibleProfile (u d : ℝ) := 0 ≤ d ∧ d/2<u

theorem mean_floor (a : Range) : startGap a/2 < initialMean a α := by
  unfold initialMean startMean
  linarith only [BuriedFV.cold_gt a α]

theorem mean_positive (a : Range) : 0 < initialMean a α := by
  linarith only [mean_floor α a,gap_floor a]

theorem profile_positive {u d : ℝ} (hp : admissibleProfile u d) : positive (profile u d) := by
  intro i
  unfold profile mode
  linarith only [hp.2,mul_nonneg (sq_nonneg (s i)) hp.1]

theorem initial_positive (a : Range) : positive (initialT a α) :=
  profile_positive ⟨(gap_floor a).le,mean_floor α a⟩

theorem decay_bounds (a : Range) (ht : 0 ≤ t) : 0 < decay a t ∧ decay a t ≤ 1 := by
  have hv := BuriedFV.density_pos a
  exact ⟨exp_pos _,exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) hv.le)⟩

theorem exact_positive (a : Range) (ht : 0 ≤ t) : positive (exactT a α t) := by
  have hd := gap_floor a
  have hb := thin_pos t
  have he := decay_bounds a ht
  apply profile_positive
  exact ⟨mul_nonneg (by positivity) he.1.le,by
    linarith only [mul_lt_mul_of_pos_right (mean_floor α a) hb,
      mul_le_mul_of_nonneg_left he.2 (mul_nonneg hd.le hb.le)]⟩

theorem exact_zero (a : Range) : exactT a α 0=initialT a α := by
  simp [exactT,initialT,density_thin (le_refl 0),decay]

theorem initial_match (a : Range) : exactCell a D B z α 0=initialRow a D B z α := by
  rw [exactCell,initialRow,exact_zero]

theorem cooling_profile (a : Range) (t u d : ℝ) :
    cooling a t (profile u d) i = -thin t*u-mode i*damping a t*d := by
  rw [cooling,lap_profile,profile,damping,weight]
  have hj := SlipShock.j_pos i
  have hρ := BuriedFV.density_pos a
  field_simp
  ring

theorem decay_deriv (a : Range) (t : ℝ) :
    HasDerivAt (decay a) (-(2*span t/BuriedFV.density a)*decay a t) t := by
  have he := hasDerivAt_id' t
  convert ((((he.const_mul 2).add (he.pow 2)).neg.div_const (BuriedFV.density a)).exp) using 1
  unfold decay span
  norm_num
  ring

theorem exact_deriv (a : Range) (ht : 0 ≤ t) :
    HasDerivAt (fun s => exactT a α s i) (cooling a t (exactT a α t) i) t := by
  have hb := Buried.density_change ht
  rw [exactT,cooling_profile]
  convert (hb.const_mul (initialMean a α)).add
    (((hb.const_mul (startGap a)).mul (decay_deriv a t)).const_mul (mode i)) using 1
  unfold damping
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.mean_floor
#print axioms Kasumi.Fan.mean_positive
#print axioms Kasumi.Fan.profile_positive
#print axioms Kasumi.Fan.initial_positive
#print axioms Kasumi.Fan.decay_bounds
#print axioms Kasumi.Fan.exact_positive
#print axioms Kasumi.Fan.exact_zero
#print axioms Kasumi.Fan.initial_match
#print axioms Kasumi.Fan.cooling_profile
#print axioms Kasumi.Fan.decay_deriv
#print axioms Kasumi.Fan.exact_deriv
