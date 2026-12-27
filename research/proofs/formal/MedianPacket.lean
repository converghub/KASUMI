import MedianJoint
import MedianPrecision

/-! The least dyadic exponent for the normalized cubic mean also holds against competitors using the entire prescribed pressure history. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

open Transfer Transfer.Compact.Packet Kasumi.BuriedFV
variable {A : Range} {J : List ℝ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem history_decision (ha : A.lo<A.hi) (hd : 0≤δ) :
    accepts δ ε=true ↔ usesHistory D g y₀ α L hL A δ ε := by
  have hv := Rat.cast_nonneg (K:=ℝ) |>.mpr hd
  rw [history_exact D g y₀ α L hL ha hv,accepts_exact,and_iff_right hv]

theorem history_exponent (ha : A.lo<A.hi) (he : 0<ε) (j : ℕ) :
    usesHistory D g y₀ α L hL A (quantum j) ε ↔ exponent ε he≤j := by
  rw [←history_decision D g y₀ α L hL ha (quantum_pos j).le,exponent_exact he j]

theorem from_packet (I : Input 0) (hi : I.ok=true) (hn : I.n=1)
    (hx : 0<ξ) (hy : ξ<1) (hs : Schedule (domain I hi) J)
    (ht : (I.time:ℝ)=J.sum) (hp : 0<J.sum)
    (hc : accepts δ (FiniteWidth.CubicWindow.target ξ)=true) :
    sixMedian D g y₀ α L hL (domain I hi) J δ (need I ξ) := by
  obtain ⟨hd,ha⟩ := (accepts_exact ..).mp hc
  obtain ⟨_,hh,_⟩ := of_decide_eq_true hi
  have hw : (domain I hi).lo<(domain I hi).hi := Rat.cast_lt.mpr hh
  have hy' : (ξ:ℝ)<1 := by exact_mod_cast hy
  obtain ⟨hv,hu,he⟩ := FiniteWidth.CubicWindow.cubic_fraction hw (Rat.cast_pos.mpr hx) hy'
  rw [FiniteWidth.CubicWindow.target_cast] at ha
  rw [at_fraction I hi hx.le hy.le,ht,hn]
  refine six D g y₀ α L hL hs hp hv hu hd ?_
  rwa [he]

theorem selected_six (I : Input 0) (hi : I.ok=true) (hn : I.n=1)
    (hx : 0<ξ) (hy : ξ<1) (hs : Schedule (domain I hi) J)
    (ht : (I.time:ℝ)=J.sum) (hp : 0<J.sum)
    (he : 0<FiniteWidth.CubicWindow.target ξ) :
    sixMedian D g y₀ α L hL (domain I hi) J
      (quantum (exponent _ he)) (need I ξ) :=
  from_packet D g y₀ α L hL I hi hn hx hy hs ht hp (chosen he)

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.history_decision
#print axioms Kasumi.Buried.Moment.Higher.Median.history_exponent
#print axioms Kasumi.Buried.Moment.Higher.Median.from_packet
#print axioms Kasumi.Buried.Moment.Higher.Median.selected_six
