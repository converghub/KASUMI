import OpticMixture
import TransferJoint

/-! Each channel is normalized by its own full output range, for the mean over N equal cells. The available error is a half-width on that mean. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
def rateGoal (a : Range) (N : ℕ) (t v : ℝ) := 32*t*axis a N v
def tolerance {R : Type} [Ring R] (N i : ℕ) (s width e : R) :=
  N*e*spanPow i s width
def oneRadius (a : Range) (N i : ℕ) (s e t : ℝ) :=
  cost a N (solo (power N i (a.lo-s)))
    (box (single (tolerance N i s (a.hi-a.lo) e))) t
def percent (a : Range) (v : ℝ) := (v-a.lo)/(a.hi-a.lo)
def allowance (N k : ℕ) (x : ℝ) := visibility N k x/(2*N)

theorem relative_width (hv : a.lo<v) (hv' : v<a.hi) :
    0<percent a v ∧ percent a v<1 := by
  have hp := sub_pos.mpr (hv.trans hv')
  exact ⟨div_pos (sub_pos.mpr hv) hp,(div_lt_one hp).mpr (by linarith only [hv'])⟩

theorem tolerance_nn (N i : ℕ) (hs : 0≤s) (hw : 0≤w) (he : 0≤e) :
    0≤tolerance N i s w e :=
  mul_nonneg (by positivity) (sub_nonneg.mpr
    (pow_le_pow_left₀ hs (le_add_of_nonneg_right hw) _))

theorem at_target (hn : 2≤N) (hk : N≤k) (hs : 0≤s) (he : 0≤e) (ht : 0<t)
    (hv : Admits a v) (hv' : v<a.hi) :
    oneRadius a N k s e t≤rateGoal a N t v ↔
    2*tolerance N k s (a.hi-a.lo) e≤sense N k s ((v-a.lo)/4) := by
  have hh := tolerance_nn N k hs (sub_nonneg.mpr a.valid) he
  have ho : a.lo-s≤a.lo := sub_le_self _ hs
  have hp := sensor N k ho
  have hu := (maximum hp.toResponse hn hh).1.1
  rw [oneRadius,cost,limit_single hp hn hh,rateGoal,mul_le_mul_iff_of_pos_left (by positivity)]
  change axis a N _≤_ ↔ _
  rw [(Transfer.growing hn a).le_iff_le hu hv,←not_lt,strict_cut hn hk ho hh hv hv',
    formula_any (by omega : 0<N) _ _ hv,sub_sub_cancel,not_lt]

theorem redundant (hn : 2≤N) (hk : k<N) (hs : 0≤s) (he : 0≤e) (ht : 0<t)
    (hv : Admits a v) (hv' : v<a.hi) :
    rateGoal a N t v<oneRadius a N k s e t := by
  have hh := tolerance_nn N k hs (sub_nonneg.mpr a.valid) he
  have ho : a.lo-s≤a.lo := sub_le_self _ hs
  have hp := sensor N k ho
  have hl := (maximum hp.toResponse hn hh).1.1
  have hu := lt_of_lt_of_le hv' (not_lt.mp (fun h => not_le.mpr hk (relevant hn ho hh h)))
  rw [oneRadius,cost,limit_single hp hn hh,rateGoal]
  exact mul_lt_mul_of_pos_left ((Transfer.growing hn a) hv hl hu) (by positivity)

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.relative_width
#print axioms Kasumi.Buried.Moment.Higher.Optic.tolerance_nn
#print axioms Kasumi.Buried.Moment.Higher.Optic.at_target
#print axioms Kasumi.Buried.Moment.Higher.Optic.redundant
