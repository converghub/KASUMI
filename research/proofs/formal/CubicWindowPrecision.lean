import CubicWindowBracket

/-! Every positive rational scalar budget gets a globally minimal dyadic exponent. No threshold exception or separate witness test remains in degree three. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {mode : Bool} {δ ε ξ : ℚ}

theorem smaller {e : ℝ} (ha : Allows mode d B) (he : e≤d) : Allows mode e B := by
  obtain ⟨p,hp,h⟩ := ha
  exact ⟨p,hp,budget_down h (span_mono _ he)⟩

theorem simple (mode : Bool) (hd : 0<d) (hh : d≤1/10) (he : d≤B) :
    Allows mode d B := by
  have hw : spanBy mode d≤1/((2:ℝ)^2+1) := by
    cases mode <;> norm_num [spanBy] <;> linarith only [hh]
  have ht := basic_width (n:=2) (by decide) (span_pos mode hd) hw
  have hs := improvement (n:=2) (by decide) ht.1
  have hc : amount 2 (spanBy mode d)≤spanBy mode B := by
    apply hs.le.trans
    apply le_trans _ (span_mono mode he)
    exact mul_le_of_le_one_left (span_pos mode hd).le (by norm_num [Lobe.lip])
  exact ⟨_,design_monic (by decide) ht.1,budget_up ((designed_iff (by decide) ht.1).mpr ht) hc⟩

def port (mode : Bool) (ε : ℚ) (j : ℕ) := accepts mode (quantum j) ε

theorem small_passes (mode : Bool) (he : 0<ε) : ∃ j, port mode ε j=true := by
  obtain ⟨j,hj⟩ := fine (lt_min (Rat.cast_pos (K:=ℝ) |>.mpr he) (by norm_num : (0:ℝ)<1/10))
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hj
  have hp := Rat.cast_pos (K:=ℝ) |>.mpr (quantum_pos j)
  exact ⟨j,(accepts_exact ..).mpr ⟨hp,simple mode hp h₂ h₁⟩⟩

theorem finer_port (hij : i≤j) (hi : port mode ε i=true) : port mode ε j=true := by
  have hu := (accepts_exact ..).mp hi
  exact (accepts_exact ..).mpr ⟨Rat.cast_pos.mpr (quantum_pos _),
    smaller hu.2 (Rat.cast_le.mpr (finer hij))⟩

theorem eventual (mode : Bool) (he : 0<ε) : ∃ j, ∀ k, port mode ε k=true ↔ j≤k := by
  have h := small_passes mode he
  exact ⟨Nat.find h,fun _ => ⟨Nat.find_min' h,fun h₀ => finer_port h₀ (Nat.find_spec h)⟩⟩

def exponent (mode : Bool) (ε : ℚ) (he : 0<ε) :=
  minimal (port mode ε) (stop (eventual mode he))

theorem exponent_exact (mode : Bool) (he : 0<ε) (j : ℕ) :
    accepts mode (quantum j) ε=true ↔ exponent mode ε he≤j :=
  minimum (eventual mode he) (stop (eventual mode he)) j

theorem globally_minimal (mode : Bool) (he : 0<ε) (hm : 0<m) (j : ℕ) :
    Solvable mode m (quantum j) ε ↔ exponent mode ε he≤j := by
  rw [←exact_solver hm (quantum_pos j),exponent_exact mode he]

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.smaller
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.simple
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.small_passes
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.finer_port
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.eventual
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.exponent_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.globally_minimal
