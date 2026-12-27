import OpticNetwork
import PacketSwift

/-! Sensor planning is needed for positive targets below the no-sensor bound. Both the domain test and the degree selection run on rational data. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)

def ceilingHeat := 32*I.time*heatGap (I.n+2) I.B I.D
def valid := decide (I.ok=true ∧ 0<I.time ∧ 0<R₀ ∧ R₀<ceilingHeat I)

theorem forRange (hi : I.ok=true) :
    (ceilingHeat I:ℝ)=rateGoal (domain I hi) (I.n+2) I.time (domain I hi).hi := by
  obtain ⟨hb,hd,_,_⟩ := data I hi
  rw [ceilingHeat,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,rational_gap,
    hb,hd,rateGoal,end_axis,exact_gap (by omega)]

theorem applies (hv : valid I R₀=true) :
    ∃ v, Trial (domain I (of_decide_eq_true hv).1) (I.n+2) I.B I.D I.time R₀ v := by
  obtain ⟨hi,ht,hr,hc⟩ := of_decide_eq_true hv
  let a := domain I hi
  have ht' : 0<(I.time:ℝ) := by exact_mod_cast ht
  have hs : 0<32*(I.time:ℝ) := by positivity
  have hh : 0<(R₀:ℝ)/(32*I.time) := div_pos (by exact_mod_cast hr) hs
  have hu : (R₀:ℝ)/(32*I.time)<splitRate a (I.n+2) := by
    rw [div_lt_iff₀ hs,mul_comm,←end_axis a (I.n+2)]
    exact (show (R₀:ℝ)<ceilingHeat I by exact_mod_cast hc).trans_eq (forRange I hi)
  have hn : 2≤I.n+2 := by omega
  obtain ⟨v,⟨h₁,he⟩,_⟩ := unique_depth hn hh.le hu.le
  obtain ⟨hb,hd,_,_⟩ := data I hi
  have hf := Transfer.growing hn a
  refine ⟨v,hn,hb,hd,ht',(hf.lt_iff_lt (left a) h₁).mp ?_,(hf.lt_iff_lt h₁ (right a)).mp ?_,?_⟩
  · rw [zero_axis hn,he];exact hh
  · rw [he,end_axis];exact hu
  change (R₀:ℝ)=32*I.time*axis a (I.n+2) v
  rw [he,mul_div_cancel₀ _ hs.ne']

theorem reachable (hv : valid I R₀=true) : Terminates (I.n+2) I.B I.D I.time R₀ := by
  obtain ⟨_,h⟩ := applies I R₀ hv
  exact end_double h

def select : Option ℕ :=
  if hv : valid I R₀=true then some (degree (I.n+2) I.B I.D I.time R₀ (reachable I R₀ hv))
  else none

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.forRange
#print axioms Kasumi.Buried.Moment.Higher.Optic.applies
#print axioms Kasumi.Buried.Moment.Higher.Optic.reachable
