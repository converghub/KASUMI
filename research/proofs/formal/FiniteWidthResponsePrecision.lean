import FiniteWidthResponseDigital

/-! Finding the first dyadic level passing both the doubled-width cutoff and the new scalar radius condition always terminates on a valid packet. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Transfer.Compact.Packet Kasumi.BuriedFV
variable (I : Input 0) (R₀ : ℚ)
variable {δ : ℚ} {J : List ℝ}

def centeredPass (δ : ℚ) :=
  admissibleQ (I.n+1) δ && goes I R₀ (I.n+2) (radius (I.n+1) δ)

def centeredPort (j : ℕ) := centeredPass I R₀ (quantum j)

theorem radiusQ_nonneg (h : Eligible n (2*(δ:ℝ))) : 0≤(radius n δ:ℚ) := by
  rw [←Rat.cast_nonneg (K:=ℝ),lift_radius]
  exact (radius_pos h.1 n).le

theorem centered_pass_exact {hi : I.ok=true}
    (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v) :
    centeredPass I R₀ δ=true ↔ Eligible (I.n+1) (2*(δ:ℝ)) ∧
      radius (I.n+1) (δ:ℝ)≤allowance (I.n+2) (I.n+2) (percent (domain I hi) v) := by
  rw [centeredPass,Bool.and_eq_true,centered_test (by omega)]
  by_cases hc : Eligible (I.n+1) (2*(δ:ℝ))
  · rw [goes_allow h le_rfl (radiusQ_nonneg hc),lift_radius]
  simp [hc]

theorem centered_finer {hi : I.ok=true}
    (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v) (hij : i≤j)
    (h₀ : centeredPort I R₀ i=true) : centeredPort I R₀ j=true := by
  obtain ⟨hu,hv⟩ := (centered_pass_exact I R₀ h).mp h₀
  have hp : 0<2*(quantum j:ℝ) := mul_pos two_pos (Rat.cast_pos.mpr (quantum_pos j))
  have hl := mul_le_mul_of_nonneg_left (Rat.cast_le (K:=ℝ) |>.mpr (finer hij)) zero_le_two
  exact (centered_pass_exact I R₀ h).mpr ⟨shorter (by omega) hp hl hu,
    (div_le_div_of_nonneg_right (amount_mono (by omega) hu hp hl) zero_le_two).trans hv⟩

theorem centered_small {hi : I.ok=true}
    (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v) :
    ∃ j, centeredPort I R₀ j=true := by
  obtain ⟨j,hj⟩ := small_passes I R₀ h
  obtain ⟨hu,hv⟩ := (exact_test I R₀ h).mp hj
  have he : 2*(quantum (j+1):ℝ)=quantum j := by
    simp only [quantum,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,pow_succ]
    ring
  refine ⟨j+1,(centered_pass_exact I R₀ h).mpr ?_⟩
  rw [radius,he]
  exact ⟨hu,(half_le_self (amount_pos hu.1 _).le).trans hv⟩

theorem centered_eventual (hv : valid I R₀=true) :
    ∃ j, ∀ l, centeredPort I R₀ l=true ↔ j≤l := by
  obtain ⟨_,h⟩ := applies I R₀ hv
  have hs := centered_small I R₀ h
  exact ⟨Nat.find hs,fun _ => ⟨Nat.find_min' hs,fun he =>
    centered_finer I R₀ h he (Nat.find_spec hs)⟩⟩

def centeredExponent (hv : valid I R₀=true) :=
  minimal (centeredPort I R₀) (stop (centered_eventual I R₀ hv))

theorem centered_exponent (hv : valid I R₀=true) (j : ℕ) :
    centeredPass I R₀ (quantum j)=true ↔ centeredExponent I R₀ hv≤j :=
  minimum (centered_eventual I R₀ hv) (stop (centered_eventual I R₀ hv)) j

theorem centered_six (hi : I.ok=true) (hs : Schedule (domain I hi) J) (ht : (I.time:ℝ)=J.sum)
    (hc : centeredPass I R₀ δ=true)
    (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i) :
    Lobe.solves D₀ g₀ y₀ α L hL (domain I hi) (I.n+1) J δ R₀ := by
  rw [centeredPass,Bool.and_eq_true,centered_test (by omega)] at hc
  obtain ⟨hu,he⟩ := hc
  rw [goes_radius I R₀ hi _ (radiusQ_nonneg hu),lift_radius,ht] at he
  obtain ⟨_,hh,_⟩ := of_decide_eq_true hi
  have ha : (domain I hi).lo<(domain I hi).hi := Rat.cast_lt.mpr hh
  exact centered_transfer D₀ g₀ y₀ α L hL ha (by omega) hs hu he

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.radiusQ_nonneg
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_pass_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_finer
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_small
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_eventual
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_exponent
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_six
