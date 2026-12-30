import ImpactCylinderRimSharp

/-! Two signed gains for an arbitrary normalized terminal velocity. No
mesh restriction enters the gains. A stopped iteration between backward
Euler and the starting energy makes both gains jointly contractive. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def dissipated (T : ℝ) := 1 - Relax.decay 1 0 T ^ 2
def implicitUnit (T : ℝ) (N : ℕ) := Relax.be 1 (meshStep T N) N
def timeGain (T : ℝ) (N : ℕ) :=
  (Relax.decay 1 0 T ^ 2 - implicitUnit T N ^ 2) / dissipated T
def solveGain (T : ℝ) (N : ℕ) (s : ℝ) :=
  (implicitUnit T N ^ 2 - s^2) / dissipated T

variable {T s : ℝ} {N : ℕ}

theorem dissipated_pos (hT : 0 < T) : 0 < dissipated T := by
  have h : Relax.decay 1 0 T < 1 := by
    rw [Relax.decay,one_mul,Real.exp_lt_one_iff]
    linarith
  exact sub_pos.mpr ((pow_lt_pow_left₀ h
    (Relax.decay_pos one_pos _ _).le (by decide : 2 ≠ 0)).trans_eq (one_pow _))

theorem ratio_time (u : ℝ) (hT : 0 < T) (N : ℕ) :
    timeGain T N * (u^2 - Relax.decay u 0 T ^ 2) =
      Relax.decay u 0 T ^ 2 - Relax.be u (meshStep T N) N ^ 2 := by
  have he : u^2 - Relax.decay u 0 T ^ 2 = dissipated T * u^2 := by
    unfold dissipated Relax.decay
    ring
  rw [he,timeGain,← mul_assoc,div_mul_cancel₀ _ (dissipated_pos hT).ne']
  unfold implicitUnit Relax.be Relax.decay
  ring

theorem ratio_solve (u s : ℝ) (hT : 0 < T) (N : ℕ) :
    solveGain T N s * (u^2 - Relax.decay u 0 T ^ 2) =
      Relax.be u (meshStep T N) N ^ 2 - (u*s)^2 := by
  have he : u^2 - Relax.decay u 0 T ^ 2 = dissipated T * u^2 := by
    unfold dissipated Relax.decay
    ring
  rw [he,solveGain,← mul_assoc,div_mul_cancel₀ _ (dissipated_pos hT).ne']
  unfold implicitUnit Relax.be
  ring

theorem ratio_sign (hT : 0 < T) (hn : 0 < N) : timeGain T N < 0 := by
  have hh : 0 < meshStep T N := div_pos hT (Nat.cast_pos.mpr hn)
  have he := Relax.strict_time 0 one_pos hh hn
  rw [last_step hn] at he
  exact div_neg_of_neg_of_pos he (dissipated_pos hT)

theorem ratio_contract (hT : 0 < T) (hn : 0 < N)
    (hs : implicitUnit T N ≤ |s|) (hs' : |s| ≤ 1) :
    solveGain T N s ≤ 0 ∧ |timeGain T N| + |solveGain T N s| ≤ 1 := by
  have hh : 0 < meshStep T N := div_pos hT (Nat.cast_pos.mpr hn)
  have hi : implicitUnit T N ^ 2 ≤ s ^ 2 :=
    sq_le_sq.mpr ((abs_of_pos (Relax.be_pos one_pos hh N)).le.trans hs)
  have he : solveGain T N s ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (dissipated_pos hT).le
  have h₂ : s^2 ≤ 1 := (sq_le_sq.mpr (hs'.trans (le_abs_self _))).trans_eq (one_pow _)
  refine ⟨he,?_⟩
  rw [abs_of_neg (ratio_sign hT hn),abs_of_nonpos he,← neg_add,timeGain,solveGain,
    ← add_div,← neg_div,div_le_one (dissipated_pos hT),dissipated]
  linarith

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.dissipated_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.ratio_time
#print axioms Kasumi.Impact.Atlas.Cylinder.ratio_solve
#print axioms Kasumi.Impact.Atlas.Cylinder.ratio_sign
#print axioms Kasumi.Impact.Atlas.Cylinder.ratio_contract
