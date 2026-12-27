import LobeJoint

/-! The simplest exact design test is one rational normalized-channel query. Its conclusion applies to all six physical outputs. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic.Lobe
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
variable {σ η : ℚ} {o : Ordering}
open Polynomial.Chebyshev
variable {p q : ℝ[X]}
variable {U V : List ℝ} {F G : ℝ → ℝ} {H A E : ℕ → ℝ}
variable (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {T₀ : Train a} {t₀ : ℝ} {J : List ℝ} {u : History a n}
open Kasumi.BuriedFV

def error (n : ℕ) (δ : ℚ) := (lip n:ℚ)*δ
def check (d : ℚ) := goes I R₀ (I.n+2) (error (I.n+1) d)
def port (j : ℕ) := check I R₀ (quantum j)

theorem lift_error (n : ℕ) (δ : ℚ) : (error n δ:ℝ)=(lip n:ℝ)*(δ:ℝ) := by
  simp only [error,lip,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div]

theorem valid_error (n : ℕ) (hd : 0≤δ) : 0≤error n δ := by unfold error lip;positivity

theorem exact {hi : I.ok=true} (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)
    (hd : 0≤δ) :
    check I R₀ δ=true ↔ (δ:ℝ)≤budget (I.n+2) (percent (domain I hi) v) := by
  rw [check,goes_allow h le_rfl (valid_error _ hd),lift_error,divider]

theorem applies_to_six (hi : I.ok=true) (hs : Schedule (domain I hi) J) (ht : (I.time:ℝ)=J.sum)
    (hd : 0≤δ) (hc : check I R₀ δ=true) :
    solves D₀ g₀ y₀ α L hL (domain I hi) (I.n+1) J δ R₀ := by
  rw [check,goes_radius I R₀ hi _ (valid_error _ hd),lift_error,ht] at hc
  obtain ⟨_,hh,_⟩ := of_decide_eq_true hi
  have ha : (domain I hi).lo<(domain I hi).hi := Rat.cast_lt.mpr hh
  exact compensation D₀ g₀ y₀ α L hL ha (by omega) hs (Rat.cast_nonneg.mpr hd) hc

theorem usable (hv : valid I R₀=true) :
    ∃ j, ∀ l, port I R₀ l=true ↔ j≤l := by
  obtain ⟨v,h⟩ := applies I R₀ hv
  have hx := (relative_width h.left h.right).1
  have hp : 0<budget (I.n+2) (percent (domain I (of_decide_eq_true hv).1) v) := by
    unfold budget;positivity
  have hu : ∃ l, port I R₀ l=true := by
    obtain ⟨j,hj⟩ := fine hp
    exact ⟨j,(exact I R₀ h (quantum_pos j).le).mpr hj⟩
  refine ⟨Nat.find hu,fun l => ⟨Nat.find_min' hu,fun hl => ?_⟩⟩
  exact (exact I R₀ h (quantum_pos l).le).mpr ((Rat.cast_le.mpr (finer hl)).trans
    ((exact I R₀ h (quantum_pos _).le).mp (Nat.find_spec hu)))

def exponent (hv : valid I R₀=true) := minimal (port I R₀) (stop (usable I R₀ hv))
theorem exponent_exact (hv : valid I R₀=true) (j : ℕ) :
    check I R₀ (quantum j)=true ↔ exponent I R₀ hv≤j :=
  minimum (usable I R₀ hv) (stop (usable I R₀ hv)) j

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.lift_error
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.valid_error
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.exact
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.applies_to_six
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.usable
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.exponent_exact
