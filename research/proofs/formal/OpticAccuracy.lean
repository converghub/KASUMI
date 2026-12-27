import OpticBudget
import CompactReading

/-! The exact sensor-design frontier, with no cap on the degree or on the nonnegative distance below the floor. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}

theorem identity (ha : a.lo<a.hi) (v : ℝ) :
    percent a v*(a.hi-a.lo)/4=(v-a.lo)/4 := by rw [percent,div_mul_cancel₀ _ (sub_pos.mpr ha).ne']

theorem pure_power (hn : 2≤N) (hk : N≤k) (he : 0≤e) (ht : 0<t)
    (hv : Admits a v) (hv' : v<a.hi) :
    oneRadius a N k 0 e t≤rateGoal a N t v ↔ e≤allowance N k (percent a v) := by
  have hw := sub_pos.mpr (hv.1.trans_lt hv')
  have hp : 0<k := by omega
  have hx : 0<(a.hi-a.lo)^k := by positivity
  rw [at_target hn hk le_rfl he ht hv hv',tolerance,spanPow,zero_add,
    zero_pow hp.ne',sub_zero,←identity (hv.1.trans_lt hv'),Transfer.Compact.pure,
    show percent a v*(a.hi-a.lo)/4=percent a v/4*(a.hi-a.lo) by ring,mul_pow,
    ←mul_assoc (coefficient N k:ℝ),←mul_assoc,allowance,visibility]
  rw [mul_le_mul_iff_of_pos_right hx,le_div_iff₀ (by positivity)]
  apply iff_of_eq
  congr 1
  ring

theorem necessary (hn : 2≤N) (hx : a.lo<v) (hy : v<a.hi) (h : First N (percent a v) k)
    (hs : 0≤s) (he : 0≤e) (ht : 0<t) (hsuc : oneRadius a N i s e t≤rateGoal a N t v) :
    e≤allowance N k (percent a v) := by
  have hv : Admits a v := ⟨hx.le,hy.le⟩
  have hi : N≤ i := not_lt.mp fun hh => not_le.mpr (redundant hn hh hs he ht hv hy) hsuc
  have hw := sub_pos.mpr (hx.trans hy)
  have hu := (at_target hn hi hs he ht hv hy).mp hsuc
  have ha := dominated hn (relative_width hx hy).1 h i hs hw
  rw [identity (hx.trans hy)] at ha
  have hh := hu.trans ha
  rw [tolerance,←mul_assoc,mul_le_mul_iff_of_pos_right
    (span_pos (by omega : 0< i) hs hw)] at hh
  rw [allowance,le_div_iff₀ (by positivity)]
  linarith only [hh]

theorem achievable (hn : 2≤N) (hx : a.lo<v) (hy : v<a.hi) (h : First N (percent a v) k)
    (he : 0≤e) (ht : 0<t) :
    (∃ i : ℕ, ∃ s : ℝ, 0≤s ∧ oneRadius a N i s e t≤rateGoal a N t v) ↔
    e≤allowance N k (percent a v) := by
  refine ⟨fun ⟨_,_,hs,hh⟩ => necessary hn hx hy h hs he ht hh,fun hh => ?_⟩
  exact ⟨k,0,le_rfl,(pure_power hn h.start he ht ⟨hx.le,hy.le⟩ hy).mpr hh⟩

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.identity
#print axioms Kasumi.Buried.Moment.Higher.Optic.pure_power
#print axioms Kasumi.Buried.Moment.Higher.Optic.necessary
#print axioms Kasumi.Buried.Moment.Higher.Optic.achievable
