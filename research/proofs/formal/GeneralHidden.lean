import GeneralHiddenReading
import GeneralHiddenCaloric

/-! An exact interval, attained minimax error and impossibility of a
uniform bound from aggregate currents in the fixed-modulus shear family. -/
noncomputable section
namespace Kasumi.General.Hidden
open Coupled

def field (a U : ℝ) (mode : Bool) : I → Bulk.Field :=
  if mode then mix a 0 U else mix 0 a U

def point (a U : ℝ) (mode : Bool) (x : X) (i : I) : Bulk.Point :=
  ⟨field a U mode i, x, 0, 0⟩

variable (a U : ℝ) (mode : Bool) (i : I) (x : X)

theorem laws : (Bulk.Point.mk (field a U mode i) x 0 0).Laws := by
  cases mode
  · exact mix_laws 0 a U i x
  · exact mix_laws a 0 U i x

theorem fluid_loss :
    loss (point a U mode x) solid false = if mode then 2 * a^2 else 0 := by
  cases mode
  · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using mix_fluid 0 a U x
  · exact mix_fluid a 0 U x

theorem solid_loss :
    loss (point a U mode x) solid true = if mode then 2 * a^2 else 4 * a^2 := by
  cases mode
  · simpa using mix_solid 0 a U x
  · simpa using mix_solid a 0 U x

theorem identical : observe (field a U false) = observe (field a U true) :=
  same U (b := 0) (c := a) (d := a) (e := 0) (by ring)

/-- This includes the entire time traces, with a fixed material assignment. -/
theorem fluid_interval (b c q : ℝ) :
    (∃ d e, observe (mix d e U) = observe (mix b c U) ∧
      loss (trial d e U x) solid false = q) ↔
    0 ≤ q ∧ q ≤ 2 * (b^2 + c^2) := by
  constructor
  · rintro ⟨d, e, sameReport, rfl⟩
    rw [mix_fluid, ← (same_iff.mp sameReport).2]
    constructor <;> linarith only [sq_nonneg d, sq_nonneg e]
  · rintro ⟨hl, hu⟩
    refine ⟨Real.sqrt (q/2), Real.sqrt (b^2 + c^2 - q/2), same U ?_, ?_⟩
    · rw [Real.sq_sqrt (by linarith only [hl]), Real.sq_sqrt (by linarith only [hu])]
      ring
    rw [mix_fluid, Real.sq_sqrt (by linarith only [hl])]
    ring

theorem joint_range (b c q r : ℝ) :
    (∃ d e, observe (mix d e U) = observe (mix b c U) ∧
      loss (trial d e U x) solid false = q ∧ loss (trial d e U x) solid true = r) ↔
    (0 ≤ q ∧ q ≤ 2 * (b^2 + c^2)) ∧ q + r = 4 * (b^2 + c^2) := by
  constructor
  · rintro ⟨d, e, hy, rfl, rfl⟩
    refine ⟨(fluid_interval U x b c _).mp ⟨d, e, hy, rfl⟩, ?_⟩
    rw [mix_fluid, mix_solid, ← (same_iff.mp hy).2]
    ring
  · rintro ⟨hi, ht⟩
    obtain ⟨d, e, hy, hq⟩ := (fluid_interval U x b c q).mpr hi
    refine ⟨d, e, hy, hq, ?_⟩
    rw [mix_fluid] at hq
    rw [mix_solid]
    linarith only [hq, ht, (same_iff.mp hy).2]

theorem simultaneous (b c : ℝ) :
    let y := observe (mix b c U)
    |level y - loss (trial b c U x) solid false| ≤ level y ∧
    |3 * level y - loss (trial b c U x) solid true| ≤ level y := by
  dsimp only
  rw [level_eq, mix_fluid, mix_solid, abs_le, abs_le]
  constructor <;> constructor <;> linarith only [sq_nonneg b, sq_nonneg c]

/-- The observer may run an arbitrary deterministic numerical experiment
using the aggregate currents, including any number of grid refinements. -/
theorem lower {Y : Type*} (process : Reading → Y) (estimate : Y → ℝ) :
    ∃ m, a^2 ≤ |estimate (process (observe (field a U m))) -
      loss (point a U m x) solid false| := by
  by_cases h : a^2 ≤ estimate (process (observe (field a U false)))
  · refine ⟨false, ?_⟩
    simp only [fluid_loss, Bool.false_eq_true, if_false, sub_zero]
    exact h.trans (le_abs_self _)
  · refine ⟨true, ?_⟩
    rw [← identical, fluid_loss, if_pos rfl]
    exact le_trans (by linarith only [not_le.mp h]) (neg_le_abs _)

theorem no_uniform_bound {Y : Type*} (process : Reading → Y) (estimate : Y → ℝ) (R : ℝ) :
    ∃ a m, R < |estimate (process (observe (field a U m))) -
      loss (point a U m x) solid false| := by
  obtain ⟨m, h⟩ := lower (R+1) U x process estimate
  exact ⟨_, _, lt_of_lt_of_le (by nlinarith only [sq_nonneg (R+1/2)]) h⟩

/-- Arbitrarily chosen liquid Mach number at the plane y=0, positive
temperatures on t ≥ 0, and all balance laws on both branches. -/
theorem at_mach (hU : 0 ≤ U) (ht : 0 ≤ x 0) (hy : x 2 = 0) :
    (∀ m r, mach (field a U m (0, r)) x = U) ∧
    (∀ m l, 0 < (field a U m l).e x ∧ (point a U m x l).Laws) ∧
    observe (field a U false) = observe (field a U true) ∧
    loss (point a U true x) solid false - loss (point a U false x) solid false = 2*a^2 := by
  refine ⟨?_, ?_, identical a U, ?_⟩
  · intro m r
    cases m
    · exact (liquid_mach 0 a U x r hU hy).2
    · exact (liquid_mach a 0 U x r hU hy).2
  · intro m l
    refine ⟨?_, laws _ _ _ _ _⟩
    cases m
    · exact mix_positive 0 a U l x ht
    · exact mix_positive a 0 U l x ht
  · simp [fluid_loss]

/-- The radius is sharp even when both estimates must be nonnegative
and their sum must agree with the observed viscous power. -/
theorem optimal (b c R : ℝ) :
    let y := observe (mix b c U)
    (∃ q r : ℝ, 0 ≤ q ∧ 0 ≤ r ∧ q + r = 4 * level y ∧
      ∀ d e, observe (mix d e U) = y →
        |q - loss (trial d e U x) solid false| ≤ R ∧
        |r - loss (trial d e U x) solid true| ≤ R) ↔ level y ≤ R := by
  dsimp only
  constructor
  · rintro ⟨q, r, _, _, _, h⟩
    have hp : 0 ≤ b^2 + c^2 := add_nonneg (sq_nonneg b) (sq_nonneg c)
    let t := Real.sqrt (b^2 + c^2)
    have ht : t^2 = b^2 + c^2 := Real.sq_sqrt hp
    have h₀ := (abs_le.mp (h 0 t (same U (by rw [zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_add, ht]))).1).2
    have h₁ := (abs_le.mp (h t 0 (same U (by rw [zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, ht]))).1).1
    rw [mix_fluid] at h₀ h₁
    rw [level_eq]
    linarith only [h₀, h₁, ht]
  · intro h
    let y := observe (mix b c U)
    have hn : 0 ≤ level y := by
      rw [show level y = _ from level_eq b c U]
      exact add_nonneg (sq_nonneg b) (sq_nonneg c)
    refine ⟨level y, 3 * level y, hn, mul_nonneg (by norm_num) hn, ?_, ?_⟩
    · change level y + 3 * level y = 4 * level y
      ring
    · intro d e hd
      have p := simultaneous U x d e
      dsimp only at p
      rw [hd] at p
      exact ⟨p.1.trans h, p.2.trans h⟩

end Kasumi.General.Hidden
#print axioms Kasumi.General.Hidden.laws
#print axioms Kasumi.General.Hidden.fluid_loss
#print axioms Kasumi.General.Hidden.solid_loss
#print axioms Kasumi.General.Hidden.identical
#print axioms Kasumi.General.Hidden.fluid_interval
#print axioms Kasumi.General.Hidden.joint_range
#print axioms Kasumi.General.Hidden.simultaneous
#print axioms Kasumi.General.Hidden.lower
#print axioms Kasumi.General.Hidden.no_uniform_bound
#print axioms Kasumi.General.Hidden.at_mach
#print axioms Kasumi.General.Hidden.optimal
