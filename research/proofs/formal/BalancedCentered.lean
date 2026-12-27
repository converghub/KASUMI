import BalancedRemainder

/-! Centred equal-weight spectra give a sharp lower bound on the reciprocal discrepancy for every fixed mean and nonzero signed moment magnitude. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

variable (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hl : a.lo≤b.lo) (hh : b.hi≤a.hi)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b)
include hn hp hb hl hh hd hm

theorem lower_response (h : Smooth a (N+3) D)
    (hv : ∀ z, Admits a z → 0≤D (N+2) z) :
    extremum b N D≤diff D S T := by
  let A := rebase (ringTrain b N 0) a hl hh
  let B := rebase (ringTrain b N Real.pi) a hl hh
  have hq : Pair N A B := widen (pair_ring b hn) hl hh
  have ho : ∀ s, truncated A B (N+1) s≤truncated S T (N+1) s := integrated_order hn hp hb hd hm
  obtain ⟨z,hz,he⟩ := compare_curvature h hn hp hq (hd.trans (cosine_oriented hb hn).symm)
    (hm.trans (cosine_mean b hn 0).symm) ho
  have h₁ : 0≤excess A B S T N := intervalIntegral.integral_nonneg a.valid
    (fun t _ => sub_nonneg.mpr (ho t))
  exact sub_nonneg.mp (he.symm ▸ (mul_nonneg (mul_nonneg (by positivity) h₁) (hv z hz)))

theorem lower_rate : splitRate b N ≤ inverse S-inverse T := by
  rw [←pole_value hn,←pole_diff]
  apply lower_response hn hp hb hl hh hd hm (pole_smooth a _)
  intro z hz
  have h1 := strong hz
  unfold pole
  positivity

omit hd in
theorem absolute_lower (hM : |lastGap N S T|=amplitude b N) :
    splitRate b N≤|inverse S-inverse T| := by
  rcases le_total (inverse T) (inverse S) with hg|hg
  · rw [abs_of_nonneg (sub_nonneg.mpr hg)]
    exact lower_rate hn hp hb hl hh ((oriented hn hp hg).trans hM) hm
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hg)]
  exact lower_rate hn (swapped hp) hb hl hh
    ((oriented hn (swapped hp) hg).trans ((abs_sub_comm _ _).trans hM)) ((same_mean hn hp).symm.trans hm)

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.lower_response
#print axioms Kasumi.Buried.Moment.Balanced.lower_rate
#print axioms Kasumi.Buried.Moment.Balanced.absolute_lower
