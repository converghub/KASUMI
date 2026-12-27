import OpticFast

/-! Return the common design report for aggregate power, raw pressure and moment-corrected pressure measurements. -/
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
variable {σ η : ℚ} {o : Ordering}
variable {hi : I.ok=true} {p : ℚ} {Z : ℚ × ℚ}
variable (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)

structure Advice where
  selected : ℕ
  lowPowerBits : ℕ
  normalizedBits : ℕ
  pressureBits : ℕ
  pressurePower : ℕ
  compensatedBits : ℕ

variable (hv : valid I R₀=true)
variable {G : ℕ → ℚ → Bool} (hf : G=goes I R₀)

theorem met : (search (I.n+2) (picked I R₀ hv) G
    (quantum (meterBits I R₀ hv G hf)) 0).isSome=true :=
  (minimum (analogue I R₀ hv hf) (stop (analogue I R₀ hv hf)) _).mpr le_rfl

def summary (G : ℕ → ℚ → Bool) (hf : G=goes I R₀) : Advice :=
  let n := picked I R₀ hv
  let j := meterBits I R₀ hv G hf
  let k := (search (I.n+2) n G (quantum j) 0).get (met I R₀ hv hf)
  ⟨n,budgetBits I R₀ hv G hf (I.n+2) le_rfl,budgetBits I R₀ hv G hf n (useful I R₀ hv),
    j,k,correctedBits I R₀ hv G hf⟩

include hv in
theorem ready (k m : ℕ) : (shortcut I R₀ k m).get=goes I R₀ := by
  obtain ⟨_,ht⟩ := applies I R₀ hv
  exact same I R₀ ht k m

def plan (m : ℕ) : Advice :=
  summary I R₀ hv (shortcut I R₀ (picked I R₀ hv) m).get (ready I R₀ hv _ m)

def recommend (m : ℕ) :=
  if hv : valid I R₀=true then some (plan I R₀ hv m) else none

theorem overview (m : ℕ) :
    let P := plan I R₀ hv m
    P.selected=picked I R₀ hv ∧ P.lowPowerBits=bits I R₀ hv (I.n+2) le_rfl ∧
    P.normalizedBits=most I R₀ hv ∧ P.pressureBits=rawBits I R₀ hv ∧
    scan I R₀ P.selected (quantum P.pressureBits) 0=some P.pressurePower ∧
    P.compensatedBits=Lobe.exponent I R₀ hv := by
  simp only [plan,ready I R₀ hv]
  exact ⟨rfl,rfl,rfl,rfl,Option.get_mem (met I R₀ hv rfl),rfl⟩

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.met
#print axioms Kasumi.Buried.Moment.Higher.Optic.ready
#print axioms Kasumi.Buried.Moment.Higher.Optic.overview
