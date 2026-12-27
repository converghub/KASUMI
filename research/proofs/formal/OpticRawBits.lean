import OpticCalibrate

/-! Minimum raw-pressure precision for the certified conversion rule, with no independent readout error. -/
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

theorem raw_precision (hv : valid I R₀=true) :
    ∃ j, ∀ l, approved I R₀ (picked I R₀ hv) l=true ↔ j≤l := by
  obtain ⟨v,h⟩ := applies I R₀ hv
  let a := domain I (of_decide_eq_true hv).1
  let n := I.n+2
  have hn : 0<n := by unfold n;omega
  have hx := (relative_width h.left h.right).1
  have hp : 0<allowance n n (percent a v) := by exact div_pos (seen hn le_rfl hx) (by positivity)
  have hq (j : ℕ) : (quantum j:ℝ)≤1 := by
    simpa [quantum] using (Rat.cast_le.mpr (finer (Nat.zero_le j)) : (quantum j:ℝ)≤quantum 0)
  have hu : ∃ l, approved I R₀ (picked I R₀ hv) l=true := by
    obtain ⟨j,hj⟩ := fine (div_pos hp (Nat.cast_pos.mpr hn : (0:ℝ)<n))
    rw [le_div_iff₀ (by positivity),mul_comm] at hj
    exact ⟨j,(approved_iff I R₀ hv h j).mpr ⟨n,le_rfl,
      (at_most n (Rat.cast_nonneg.mpr (quantum_pos _).le) (hq j)).trans hj⟩⟩
  refine ⟨Nat.find hu,fun l => ⟨Nat.find_min' hu,fun hl => ?_⟩⟩
  obtain ⟨i,hi,hc⟩ := (approved_iff I R₀ hv h _).mp (Nat.find_spec hu)
  exact (approved_iff I R₀ hv h l).mpr
    ⟨i,hi,(worse i (Rat.cast_le.mpr (finer hl)) (hq _)).trans hc⟩

def rawBits (hv : valid I R₀=true) :=
  minimal (approved I R₀ (picked I R₀ hv)) (stop (raw_precision I R₀ hv))

theorem minimum_raw (hv : valid I R₀=true) (j : ℕ) :
    supported (domain I (of_decide_eq_true hv).1) (I.n+2) (quantum j) 0 I.time R₀ ↔
      rawBits I R₀ hv≤j := by
  have hn := minimum (raw_precision I R₀ hv) (stop (raw_precision I R₀ hv)) j
  rw [approved,scan_exact I R₀ hv (quantum_pos j).le
    (by simpa [quantum] using finer (Nat.zero_le j)) le_rfl,Rat.cast_zero] at hn
  exact hn

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.raw_precision
#print axioms Kasumi.Buried.Moment.Higher.Optic.minimum_raw
