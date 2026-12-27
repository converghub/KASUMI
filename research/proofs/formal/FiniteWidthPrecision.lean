import FiniteWidthReadout

/-! Halving the width eventually succeeds. The reported exponent is minimal for this certificate, which requires eligibility as well as the radius test. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Transfer.Compact.Packet Kasumi.BuriedFV

variable (I : Input 0) (R₀ : ℚ)
variable {δ : ℚ} {J : List ℝ}

def passes (δ : ℚ) :=
  eligibleQ (I.n+1) δ && goes I R₀ (I.n+2) (amount (I.n+1) δ)

def port (j : ℕ) := passes I R₀ (quantum j)

theorem amount_mono (hn : 1≤n) (h : Eligible n y) (hx : 0<x) (he : x≤y) :
    amount n x≤amount n y :=
  floor_bound hn (shorter hn hx he h).1 ⟨_,design_monic hn h.1,
    budget_down ((designed_iff hn h.1).mpr h) he⟩

theorem amountQ_nonneg (h : Eligible n (δ:ℝ)) : 0≤(amount n δ:ℚ) := by
  rw [←Rat.cast_nonneg (K:=ℝ),lift_amount]
  exact (amount_pos h.1 n).le

theorem exact_test {hi : I.ok=true} (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v) :
    passes I R₀ δ=true ↔ Eligible (I.n+1) (δ:ℝ) ∧
      amount (I.n+1) (δ:ℝ)≤allowance (I.n+2) (I.n+2) (percent (domain I hi) v) := by
  rw [passes,Bool.and_eq_true,check_exact (by omega)]
  by_cases hc : Eligible (I.n+1) (δ:ℝ)
  · rw [goes_allow h le_rfl (amountQ_nonneg hc),lift_amount]
  simp [hc]

theorem finer_passes {hi : I.ok=true} (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)
    (hij : i≤j) (h₀ : port I R₀ i=true) : port I R₀ j=true := by
  obtain ⟨hu,hv⟩ := (exact_test I R₀ h).mp h₀
  have hp := Rat.cast_pos (K:=ℝ) |>.mpr (quantum_pos j)
  have hl := Rat.cast_le (K:=ℝ) |>.mpr (finer hij)
  exact (exact_test I R₀ h).mpr ⟨shorter (by omega) hp hl hu,
    (amount_mono (by omega) hu hp hl).trans hv⟩

theorem small_passes {hi : I.ok=true} (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v) :
    ∃ j, port I R₀ j=true := by
  have hx := (relative_width h.left h.right).1
  have hb : 0<Lobe.budget (I.n+2) (percent (domain I hi) v) := by unfold Lobe.budget;positivity
  obtain ⟨j,hj⟩ := fine (lt_min hb (by positivity : (0:ℝ)<1/(((I.n+1:ℕ):ℝ)^2+1)))
  obtain ⟨hh,hs⟩ := le_min_iff.mp hj
  have hp : (0:ℝ)<quantum j := Rat.cast_pos.mpr (quantum_pos _)
  have hu := basic_width (by omega) hp hs
  exact ⟨j,(exact_test I R₀ h).mpr ⟨hu,(improvement (by omega) hu.1).le.trans
    ((Lobe.divider (I.n+1) _ _).mpr hh)⟩⟩

theorem eventual (hv : valid I R₀=true) : ∃ j, ∀ l, port I R₀ l=true ↔ j≤l := by
  obtain ⟨_,h⟩ := applies I R₀ hv
  have hs := small_passes I R₀ h
  exact ⟨Nat.find hs,fun _ => ⟨Nat.find_min' hs,fun he =>
    finer_passes I R₀ h he (Nat.find_spec hs)⟩⟩

def exponent (hv : valid I R₀=true) := minimal (port I R₀) (stop (eventual I R₀ hv))

theorem exponent_exact (hv : valid I R₀=true) (j : ℕ) :
    passes I R₀ (quantum j)=true ↔ exponent I R₀ hv≤j :=
  minimum (eventual I R₀ hv) (stop (eventual I R₀ hv)) j

theorem applies_to_six (hi : I.ok=true) (hs : Schedule (domain I hi) J) (ht : (I.time:ℝ)=J.sum)
    (hc : passes I R₀ δ=true)
    (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i) :
    Lobe.solves D₀ g₀ y₀ α L hL (domain I hi) (I.n+1) J δ R₀ := by
  rw [passes,Bool.and_eq_true,check_exact (by omega)] at hc
  obtain ⟨hu,he⟩ := hc
  rw [goes_radius I R₀ hi _ (amountQ_nonneg hu),lift_amount,ht] at he
  obtain ⟨_,hh,_⟩ := of_decide_eq_true hi
  have ha : (domain I hi).lo<(domain I hi).hi := Rat.cast_lt.mpr hh
  exact compensation D₀ g₀ y₀ α L hL ha (by omega) hs hu he

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.amount_mono
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.amountQ_nonneg
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.exact_test
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.finer_passes
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.small_passes
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.eventual
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.exponent_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.applies_to_six
