import ImpactLensExactThreshold

/-! The total exact design algorithm first tests an inequality between rational numbers. On success it returns the earliest dyadic trial fitting the requested half-width budget. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def viable (p : ℚ) (n : ℕ) := legal (trial n) ∧ clearance (trial n) ≤ p

instance (p : ℚ) (n : ℕ) : Decidable (viable p n) := by unfold viable; infer_instance

theorem attainable (p : ℚ) : accepted p ↔ ∃ n, viable p n := by
  rw [permission]
  constructor
  · intro h
    obtain ⟨n,hl,hc⟩ := (search_limit _ h).exists
    exact ⟨n,hl,Rat.cast_le.mp hc.le⟩
  rintro ⟨n,hl,hc⟩
  exact (strict_limit hl).trans_le (Rat.cast_le.mpr hc)

def design (p : ℚ) : Option ℕ :=
  if h : accepted p then some (Nat.find ((attainable p).mp h)) else none

theorem rejected (p : ℚ) : design p = none ↔ (p:ℝ) ≤ 2/contrast-2 := by
  rw [←not_lt,← permission]
  unfold design
  split <;> simp_all

theorem selected (p : ℚ) (n : ℕ) :
    design p = some n ↔ viable p n ∧ ∀ k < n, ¬ viable p k := by
  unfold design
  split
  · rw [Option.some.injEq,Nat.find_eq_iff]
  next h =>
    rw [attainable] at h
    exact iff_of_false (by simp) (fun hh => h ⟨n,hh.1⟩)

theorem succeeds {p : ℚ} (h : 2/contrast-2 < (p:ℝ)) :
    ∃ n, design p = some n ∧ legal (trial n) ∧ (clearance (trial n) : ℝ) ≤ p := by
  cases he : design p with
  | none => exact ((not_le.mpr h) ((rejected p).mp he)).elim
  | some n =>
    obtain ⟨⟨hl,hk⟩,_⟩ := (selected p n).mp he
    exact ⟨n,rfl,hl,Rat.cast_le.mpr hk⟩

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.attainable
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.rejected
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.selected
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.succeeds
