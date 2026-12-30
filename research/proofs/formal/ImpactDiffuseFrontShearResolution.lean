import ImpactDiffuseFrontShearEstimate

/-!
A uniform finite sample count for the unsheared or sheared front. The input noise η is
relative to the temperature jump, which tends to zero in the weak-shock limit. Consequently no
uniform guarantee for a fixed absolute instrument noise is asserted.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Real

def count (η tol : ℝ) := ⌈2*log 4 / (tol-4*log 4*η)⌉₊

variable (η tol : ℝ) (h : 4*log 4*η < tol)

include h in
theorem enough (n : ℕ) (hn : count η tol ≤ n) : 4 * budget n η < tol := by
  have hn' : 2*log 4 / (tol-4*log 4*η) < (n:ℝ)+1 :=
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)).trans_lt (lt_add_one _)
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hn'
  rw [budget,show 4*(log 4*(1/(2*((n:ℝ)+1))+η)) =
    2*log 4/((n:ℝ)+1)+4*log 4*η by field_simp; ring,←lt_sub_iff_add_lt,div_lt_iff₀ hp]
  rwa [mul_comm _ ((n:ℝ)+1)]

include h in
theorem sufficient (hη : 0 ≤ η) (n : ℕ) (hn : count η tol ≤ n)
    (D : Regime) (G : Plane → ℝ) (y : ℝ) (q : ℕ → ℝ)
    (hg : Common D.toMedium G) (hq : Samples D G y n q η) :
    |estimate D y n q - frontHeat D G y| < tol * frontHeat D G y := by
  apply (relative_error hg hq hη).trans
  rw [mul_comm tol]
  exact mul_lt_mul_of_pos_left (enough η tol h n hn) (physical D G hg y).2.1

include h in
theorem physical_certificate (hη : 0 ≤ η) (n : ℕ) (hn : count η tol ≤ n)
    (D : Regime) (P : Waves) (G : Plane → ℝ) (x : X) (hx : OnPlane D x)
    (hg : Common D.toMedium G) (q : ℕ → ℝ) (hq : Samples D G (x 2) n q η) :
    let u := alternative (hg D rfl P).unsheared.accounts.1.1
    let H := Interface.heating (body D P false) (body D P true) x ν D.speed u
      (ent D false (x 2)) (ent D true (x 2))
    let W := Interface.isentropic (body D P false) (body D P true) x ν D.speed u
      (ent D false (x 2)) (ent D true (x 2))
    let Z := estimate D (x 2) n q
    |Z - H| < tol * H ∧ |Z - H| < radius D (x 2) n η ∧
      |(D.input-Z) - W| < radius D (x 2) n η ∧ H + W = D.input := by
  dsimp only
  obtain ⟨hw,hh⟩ := (hg D rfl P).caloric x hx
  rw [hw,hh]
  exact ⟨sufficient η tol h hη n hn D _ _ _ hg hq,heat_error hg hq,work_error hg hq,
    (add_comm _ _).trans (fixed_total D _)⟩

theorem exact_certificate (ht : 0 < tol) (D : Regime) (G : Plane → ℝ) (y : ℝ)
    (hg : Common D.toMedium G) :
    let n := count 0 tol
    |estimate D y n (sampleValue D G y n) - frontHeat D G y| < tol * frontHeat D G y :=
  sufficient 0 tol (by rwa [mul_zero]) le_rfl _ le_rfl D _ _ _ hg (exact_samples D G y _)

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.enough
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.sufficient
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.physical_certificate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.exact_certificate
