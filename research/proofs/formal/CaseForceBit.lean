import CaseForceBitFlux
import CaseForceBitBound
import CaseForceBitRound

/-! A single shared-face tie worsens the once-rounded x contribution.
The comparison starts at the frozen cube-x graph and its integrated
loads. It covers exact scalar accumulation followed by one final
rounding to nearest, independently of the rule for final ties. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork Kasumi.CaseForce.Binary64 Kasumi.WallLedger

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem bit_unique {x a b : ℝ} (ha : StrictRN x a) (hb : Nearest x b) : b = a := by
  by_contra h
  exact (not_lt.mpr (hb.2 a ha.1)) (ha.2 b hb.1 h)

theorem bit_adjacent (t : ℝ) (ht : FiniteValue t) :
    t ≤ 8852406848632216 / 2^57 ∨ 8852406848632217 / 2^57 ≤ t := by
  by_contra! h
  obtain ⟨m,e,hm,_,_,he⟩ := ht
  have a := (div_lt_iff₀ (by norm_num : (0:ℝ) < 2^57)).mp h.1
  have b := (lt_div_iff₀ (by norm_num : (0:ℝ) < 2^57)).mp h.2
  have large : (2:ℝ)^52 ≤ |t| * 2^57 := by
    have u := mul_le_mul_of_nonneg_right (le_abs_self t) (by norm_num : (0:ℝ) ≤ 2^57)
    linarith only [u,a]
  let k : ℤ := m * 2^(e+57).toNat
  have hk : t * 2^57 = (k:ℝ) := significand_shift hm he large
  rw [hk] at a b
  have u : 8852406848632216 < k := by exact_mod_cast a
  have v : k < 8852406848632217 := by exact_mod_cast b
  omega

/-- All final nearest choices agree for the ideal, 3, 20 and 28.
Mask 2 is the immediate lower neighbor. -/
theorem bit_outputs (z a b c d : ℝ) (hz : Nearest projected z)
    (ha : Nearest (written (field 3)) a) (hb : Nearest (written (field 2)) b)
    (hc : Nearest (written (field 20)) c) (hd : Nearest (written (field 28)) d) :
    a = z ∧ c = z ∧ d = z ∧ b + 1 / 2^57 = z ∧ b < z ∧
    ∀ t : ℝ, FiniteValue t → t ≤ b ∨ z ≤ t := by
  obtain ⟨h,i,j⟩ := bit_rounding
  obtain ⟨k,l⟩ := pair_rounding
  rw [bit_unique h hz,bit_unique i ha,bit_unique j hb,bit_unique k hc,bit_unique l hd]
  exact ⟨rfl,rfl,rfl,by norm_num,by norm_num,bit_adjacent⟩

/-- A nearest tie switched to even at edge 41 makes the residual vector
more balanced and the weighted correction closer, yet the final scalar
ceases to be correctly rounded relative to the ideal projection. -/
theorem bit_comparison :
    Rounded (field 3) ∧ Rounded (field 2) ∧
    Tie (input 41) (field 2 41) (field 3 41) ∧
    field 2 41 = field 3 41 + 1 / 2^59 ∧
    (∀ e : Edge, e ≠ 41 → field 2 e = field 3 e) ∧
    loss (field 2) < loss (field 3) ∧
    (∀ F : (Fin 116 → ℝ) → ℝ, ConvexOn ℝ Set.univ F →
      (∀ σ : Equiv.Perm (Fin 116), ∀ x, F (x ∘ σ) = F x) →
      F (residual (field 2)) ≤ F (residual (field 3))) ∧
    (∀ F : (Fin 116 → ℝ) → ℝ, StrictConvexOn ℝ Set.univ F →
      (∀ σ : Equiv.Perm (Fin 116), ∀ x, F (x ∘ σ) = F x) →
      F (residual (field 2)) < F (residual (field 3))) ∧
    (∀ p : ℝ, 1 < p → ∑ t, |residual (field 2) t| ^ p <
      ∑ t, |residual (field 3) t| ^ p) ∧
    (∑ t, |residual (field 2) t|) = ∑ t, |residual (field 3) t| ∧
    peak (field 3) = peak (field 2) ∧
    |drag (field 3)| < |drag (field 2)| ∧
    StrictRN projected (8852406848632217 / 2^57) ∧
    StrictRN (written (field 3)) (8852406848632217 / 2^57) ∧
    StrictRN (written (field 2)) (8852406848632216 / 2^57) :=
  ⟨fields_nearest _,fields_nearest _,bit_midpoint.2.2.1,bit_field.1,bit_field.2,
    bit_better_flux,bit_convex,bit_strict,bit_powers,bit_one,bit_midpoint.2.2.2,
    bit_drag.2.2,bit_rounding⟩

end Kasumi.CaseForce.Cube
#print axioms Kasumi.CaseForce.Cube.bit_unique
#print axioms Kasumi.CaseForce.Cube.bit_adjacent
#print axioms Kasumi.CaseForce.Cube.bit_outputs
#print axioms Kasumi.CaseForce.Cube.bit_comparison
