import GeneralHiddenFamily

/-! Aggregate currents are observed as entire space-time functions.
A stronger experiment can also retain tagged pair sums of mass and
both deformation currents, including the liquid and each solid pair. -/
noncomputable section
namespace Kasumi.General.Hidden
open Coupled Finset

@[ext]
structure Reading where
  mass : Current
  momentum : Axis → Current
  thermal : Current
  total : Current
  column : Axis → Current
  evolution : Axis → Axis → Current
  pairMass : Fin 4 → Current
  pairColumn : Fin 4 → Axis → Current
  pairEvolution : Fin 4 → Axis → Axis → Current

def observe (f : I → Bulk.Field) : Reading where
  mass k x := ∑ i, (f i).mass k x
  momentum l k x := ∑ i, (f i).momentum l k x
  thermal k x := ∑ i, (f i).thermal k x
  total k x := ∑ i, (f i).total k x
  column l k x := ∑ i, (f i).column l k x
  evolution j l k x := ∑ i, (f i).evolution j l k x
  pairMass l k x := ∑ r, (f (l,r)).mass k x
  pairColumn l j k x := ∑ r, (f (l,r)).column j k x
  pairEvolution l j m k x := ∑ r, (f (l,r)).evolution j m k x

variable {b c d e : ℝ}

theorem same (U : ℝ) (h : b^2+c^2=d^2+e^2) :
    observe (mix b c U) = observe (mix d e U) := by
  apply Reading.ext
  · exact funext fun k => funext fun x => scalar_same b c U h (mass_visible U x k)
  · exact funext fun i => funext fun k => funext fun x =>
      scalar_same b c U h (momentum_visible U x i k)
  · exact funext fun k => funext fun x => scalar_same b c U h (thermal_visible U x k)
  · exact funext fun k => funext fun x => scalar_same b c U h (total_visible U x k)
  · exact funext fun i => funext fun k => funext fun x =>
      scalar_same b c U h (column_visible U x i k)
  · exact funext fun i => funext fun j => funext fun k => funext fun x =>
      scalar_same b c U h (evolution_visible U x i j k)
  · funext l k x
    simp only [observe, pair_mass]
  · funext l j k x
    simp only [observe, pair_column]
  · funext l j m k x
    simp only [observe, pair_evolution]

/-- The unit-time thermal density determines the sum of squares. -/
def level (y : Reading) : ℝ := (y.thermal 0 (basis 0) - 8) / 4

def meanVelocity (y : Reading) : ℝ := y.momentum 0 0 0 / 8

theorem level_eq (b c U : ℝ) : level (observe (mix b c U)) = b^2+c^2 := by
  simp +decide [level, observe, mix, Bulk.Field.thermal, Bulk.Field.mass,
    Shear.field, basis, Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool, slope]
  ring

theorem mean_eq (b c U : ℝ) : meanVelocity (observe (mix b c U)) = U := by
  simp [meanVelocity, observe, mix, Bulk.Field.momentum, Bulk.Field.traction, Bulk.Field.mass,
    Shear.field, Fintype.card_prod]

theorem same_iff {U V : ℝ} :
    observe (mix b c U) = observe (mix d e V) ↔ U = V ∧ b^2+c^2=d^2+e^2 := by
  constructor
  · intro h
    exact ⟨by rw [← mean_eq b c U, h, mean_eq], by rw [← level_eq b c U, h, level_eq]⟩
  · rintro ⟨rfl, h⟩
    exact same _ h

end Kasumi.General.Hidden
#print axioms Kasumi.General.Hidden.same
#print axioms Kasumi.General.Hidden.level_eq
#print axioms Kasumi.General.Hidden.mean_eq
#print axioms Kasumi.General.Hidden.same_iff
