import ImpactDiffuseFrontShearBandEstimate

/-!
One explicit count for a simultaneous relative guarantee at every point and every unit-time,
unit-depth band. With n temperature samples the spatial trapezoid rule uses n+1 panels and n+2
nodes. All arithmetic is real. The guarantee excludes floating-point, geometric and
flow-discretization errors.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Real Calorimetry

def bandCount (η tol : ℝ) := ⌈2*(log 4 + (1/4+log 2))/(tol-4*log 4*η)⌉₊

variable (η tol : ℝ) (h : 4*log 4*η < tol) (n : ℕ) (hn : bandCount η tol ≤ n)

theorem band_formula : 4 * bandBudget n n η =
    2*(log 4 + (1/4+log 2))/((n:ℝ)+1) + 4*log 4*η := by
  rw [bandBudget,budget]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

include h hn in
theorem band_enough : 4 * bandBudget n n η < tol := by
  have ha : 2*(log 4 + (1/4+log 2))/(tol-4*log 4*η) < (n:ℝ)+1 :=
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)).trans_lt (lt_add_one _)
  rw [div_lt_iff₀ (sub_pos.mpr h)] at ha
  rw [band_formula,←lt_sub_iff_add_lt,div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1),
    mul_comm _ ((n:ℝ)+1)]
  exact ha

include h hn in
theorem table_all (hη : 0 ≤ η) (D : Regime) (G : Plane → ℝ) (q : Fin n → ℝ)
    (hg : Common D.toMedium G) (hq : TableOK D G q η) :
    (∀ y, |tableHeat D q y - frontHeat D G y| < tol * frontHeat D G y) ∧
    ∀ (P : Waves) (a b : ℝ), a < b →
      let H := Calorimetry.shock (experiment D P) G (sensor D P a b).φ
      let W := Flow.work (mesh D P) (loads (experiment D P) G) (sensor D P a b).φ
      let Z := bandEstimate a b n D q
      |Z-H| < tol*H ∧ |Z-H| < (b-a)*D.heating*bandBudget n n η ∧
        |(D.input*(b-a)-Z)-W| < (b-a)*D.heating*bandBudget n n η ∧
        ∀ i : Fin 4, Flow.heats (mesh D P) (loads (experiment D P) G)
          (sensor D P a b).φ i.succ = 0 := by
  have hs := band_enough η tol h n hn
  constructor
  · intro y
    have hp : budget n η < bandBudget n n η :=
      lt_add_of_pos_right _ (div_pos (add_pos (by norm_num) (log_pos (by norm_num)))
        (by positivity))
    apply (table_relative y hg hq hη).trans
    rw [mul_comm tol]
    exact mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_left hp (by norm_num)).trans hs)
      (physical D G hg y).2.1
  intro P a b ha
  refine ⟨?_,band_error a b n P hg hq hη ha,band_work_error a b n P hg hq hη ha,inactive _ _ _ _⟩
  apply (band_relative a b n P hg hq hη ha).trans_le
  rw [mul_comm tol]
  exact mul_le_mul_of_nonneg_left hs.le
    (((hg D rfl P).accounts (sensor D P a b)).1 0)

theorem window_exact (ht : 0 < tol) (D : Regime) (P : Waves) (G : Plane → ℝ)
    (hg : Common D.toMedium G) (a b : ℝ) (ha : a < b) :
    let n := bandCount 0 tol
    let H := Calorimetry.shock (experiment D P) G (sensor D P a b).φ
    |bandEstimate a b n D (readings D G n) - H| < tol*H :=
  ((table_all 0 tol (by rwa [mul_zero]) _ le_rfl le_rfl D G _
    hg (table_exact D G)).2 P a b ha).1

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_formula
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_enough
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.table_all
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.window_exact
