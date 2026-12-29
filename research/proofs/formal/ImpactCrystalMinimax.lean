import ImpactCrystalRange

/-! Exact minimax error on the two-sided window. Every deterministic
estimator on full observed fields has at least this error on the larger
class of compatible laws. Measurements have no noise in this argument. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

variable (A : Crystal) {ν : Vec} (v : Vec) {d : ℝ}

theorem endpoint_order (hd : 0 < d) : lower A d < upper A d :=
  (interval_bounds A hd).2.1.trans (interval_bounds A hd).2.2.1

theorem interval_minimax (hd : 0 < d) (y r : ℝ) :
    (∀ q, lower A d ≤ q ∧ q ≤ upper A d → |q-y| ≤ r) ↔
    |y-center A d| + radius A d ≤ r := by
  have h := (endpoint_order A hd).le
  rw [←le_sub_iff_add_le,abs_le,center,radius]
  constructor
  · intro hq
    have hl := (abs_le.mp (hq _ ⟨le_rfl,h⟩)).1
    have hr := (abs_le.mp (hq _ ⟨h,le_rfl⟩)).2
    constructor <;> linarith only [hl,hr]
  rintro ⟨hl,hr⟩ q ⟨h₁,h₂⟩
  rw [abs_le]
  constructor <;> linarith only [hl,hr,h₁,h₂]

theorem window_minimax (hd : 0 < d) (y r : ℝ) :
    (∀ z, |z| ≤ window A d → |irreversible A d z - y| ≤ r) ↔
    |y-center A d| + radius A d ≤ r := by
  rw [←interval_minimax A hd]
  constructor
  · intro h q hq
    obtain ⟨z,hz,rfl⟩ := (window_range A d q).mpr hq
    exact h z hz
  exact fun h z hz => h _ ((window_range A d _).mp ⟨z,hz,rfl⟩)

theorem unique_estimate (hd : 0 < d) (y : ℝ) :
    (∀ z, |z| ≤ window A d → |irreversible A d z - y| ≤ radius A d) ↔
    y = center A d := by
  rw [window_minimax A hd]
  simp [sub_eq_zero]

theorem stable_lower_bound (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) {y r : ℝ}
    (h : ∀ q, compatible A ν v d q → |q-y| ≤ r) :
    |y-center A d| + radius A d ≤ r :=
  (interval_minimax A hd y r).mp fun _ hq => h _ (inner_interval A v hn hd hu hq)

theorem extremal (hd : 0 < d) (y : ℝ) :
    ∃ q, (q = lower A d ∨ q = upper A d) ∧
      |q-y| = |y-center A d| + radius A d := by
  have h := endpoint_order A hd
  unfold center radius
  rcases le_total y ((lower A d + upper A d)/2) with hy|hy
  · refine ⟨upper A d,Or.inr rfl,?_⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ upper A d-y),abs_of_nonpos (sub_nonpos.mpr hy)]
    ring
  refine ⟨lower A d,Or.inl rfl,?_⟩
  rw [abs_of_nonpos (by linarith : lower A d-y ≤ 0),abs_of_nonneg (sub_nonneg.mpr hy)]
  ring

theorem decoder_failure (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (decode : Body → Body → Vec → ℝ → ℝ) :
    let y := decode (crystal A ν v 0) (crystal A ν v d) ν (speed A ν v d)
    ∃ q, compatible A ν v d q ∧
      |q-y| = |y-center A d| + radius A d ∧
      impedance A d * A.T * window A d ≤ |q-y| := by
  let y := decode (crystal A ν v 0) (crystal A ν v d) ν (speed A ν v d)
  obtain ⟨q,hq,he⟩ := extremal A hd y
  have h := (endpoint_order A hd).le
  refine ⟨q,inner_interval A v hn hd hu ?_,he,?_⟩
  · rcases hq with rfl|rfl
    · exact ⟨le_rfl,h⟩
    exact ⟨h,le_rfl⟩
  exact (radius_floor A hd).2.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans_eq he.symm)

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.endpoint_order
#print axioms Kasumi.Impact.CrystalStability.interval_minimax
#print axioms Kasumi.Impact.CrystalStability.window_minimax
#print axioms Kasumi.Impact.CrystalStability.unique_estimate
#print axioms Kasumi.Impact.CrystalStability.stable_lower_bound
#print axioms Kasumi.Impact.CrystalStability.extremal
#print axioms Kasumi.Impact.CrystalStability.decoder_failure
