import FiniteWidthResponseForce

/-! The rejected subwindow need not lie within the exact construction regime. The witness only invokes the unconditional fixed-step lower bound. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {δ : ℚ}

def witnessHalf (n j : ℕ) : ℚ := min (quantum (j-1)) (1/(2*((n:ℚ)+1)))

def centeredStrong (hv : valid I R₀=true) : Bool :=
  let j := centeredExponent I R₀ hv
  j==0 || !(goes I R₀ (I.n+2) (radius (I.n+1) (witnessHalf (I.n+1) j)))

theorem witness_range (hn : 1≤n) (j : ℕ) :
    2*(witnessHalf n j:ℝ)∈Ioo (0:ℝ) 1 := by
  have hp : 0<(n:ℚ) := by positivity
  have hh : (0:ℚ)<witnessHalf n j := lt_min (quantum_pos _) (by positivity)
  have ht : witnessHalf n j<1/2 := (min_le_right _ _).trans_lt
    (one_div_lt_one_div_of_lt (by norm_num) (by linarith only [hp]))
  have hq : (witnessHalf n j:ℝ)<1/2 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr ht
  exact ⟨mul_pos two_pos (Rat.cast_pos.mpr hh),by linarith only [hq]⟩

theorem witness_prior (h : i<j) (n : ℕ) : witnessHalf n j≤quantum i :=
  (min_le_left _ _).trans (finer (show i≤j-1 by omega))

theorem centered_global {hi : I.ok=true}
    (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)
    (hm : 0<m) (hv : valid I R₀=true) (hs : centeredStrong I R₀ hv=true) (j : ℕ) :
    CanRespond (I.n+1) m (percent (domain I hi) v) (quantum j) ↔ centeredExponent I R₀ hv≤j := by
  constructor
  · intro hc
    by_contra! hh
    have hw := witness_range (show 1≤I.n+1 by omega) (centeredExponent I R₀ hv)
    have hu := subwindow_forces (by omega) hm hc hw (Rat.cast_le.mpr (witness_prior hh (I.n+1)))
    have ha : 0≤(radius (I.n+1) (witnessHalf (I.n+1) (centeredExponent I R₀ hv)):ℚ) := by
      rw [←Rat.cast_nonneg (K:=ℝ),lift_radius]
      exact (radius_pos hw _).le
    rw [←lift_radius,←goes_allow h le_rfl ha] at hu
    have h₀ : centeredExponent I R₀ hv≠0 := by omega
    simp [centeredStrong,hu,h₀] at hs
  exact fun he => ((centered_pass_iff I R₀ h hm).mp ((centered_exponent I R₀ hv j).mpr he)).2

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.witness_range
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.witness_prior
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_global
