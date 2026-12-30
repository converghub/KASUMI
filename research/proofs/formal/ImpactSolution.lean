import ImpactReleaseLedger

/-! A common caloric result for all nine combinations of reflected waves.
Selection uses the sign of the *computed* second pressure change. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Film

variable (d : Setup) {S : Stack} (w : Window S)

def ledger := if S.water.delta S.load < 0 then Release.ledger d w else Film.ledger d w
def storage := if S.water.delta S.load < 0 then Release.storage d w else Film.storage d w
def exposure := if S.water.delta S.load < 0 then Release.exposure w else waterMass S * elapsed w
def liquidTotal := 4 * exposure w * fluidRate d
def slipTotal := 4 * exposure w * jointRate d

theorem exposure_bounds :
    waterMass S * elapsed w / 2 < exposure w ∧ exposure w ≤ waterMass S * elapsed w ∧
    (exposure w < waterMass S * elapsed w ↔ S.water.delta S.load < 0) := by
  unfold exposure
  split
  · rename_i hn
    have hb := Release.exposure_bounds w hn
    exact ⟨hb.1,hb.2.le,iff_of_true hb.2 hn⟩
  rename_i hn
  exact ⟨half_lt_self (mul_pos (water_mass_pos S) (elapsed_pos w)),le_rfl,
    iff_of_false (lt_irrefl _) hn⟩

theorem exposure_pos : 0 < exposure w :=
  (half_pos (mul_pos (water_mass_pos S) (elapsed_pos w))).trans (exposure_bounds w).1

theorem entries (h : S.Oriented) :
    Balance.heats (ledger d w) =
      ![4*w.events,dragTotal d w,liquidTotal d w,solidTotal d w,slipTotal d w] := by
  unfold ledger liquidTotal slipTotal exposure
  split
  · rename_i hn
    exact Release.entries d w h hn
  rename_i hn
  rw [Film.entries d w h (le_of_not_gt hn),Film.liquidTotal,Film.slipTotal,mul_assoc 4 (waterMass S)]

theorem storage_change (h : S.Oriented) :
    (ledger d w).last - (ledger d w).first = storage d w := by
  unfold storage ledger
  split
  · exact Release.storage_change d w h (by assumption)
  exact Film.storage_change d w h (le_of_not_gt (by assumption))

theorem strictly_positive (h : S.Oriented) :
    ∀ i, 0 < Balance.heats (ledger d w) i := by
  unfold ledger
  split
  · exact Release.strictly_positive d w h (by assumption)
  exact Film.strictly_positive d w h (le_of_not_gt (by assumption))

theorem five (h : S.Oriented) : Balance.Closed (ledger d w) := by
  unfold ledger
  split
  · exact Release.five d w h (by assumption)
  exact Film.five d w h (le_of_not_gt (by assumption))

theorem ratio (h : S.Oriented) :
    Balance.heats (ledger d w) 4 / Balance.heats (ledger d w) 2 = d.V / d.α := by
  rw [entries d w h]
  change (4 * exposure w * jointRate d) / (4 * exposure w * fluidRate d) = _
  have m := exposure_pos w
  have v := d.viscosity
  have s := d.shear
  rw [jointRate,fluidRate]
  field_simp
  ring

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.exposure_bounds
#print axioms Kasumi.Impact.Solution.exposure_pos
#print axioms Kasumi.Impact.Solution.entries
#print axioms Kasumi.Impact.Solution.storage_change
#print axioms Kasumi.Impact.Solution.strictly_positive
#print axioms Kasumi.Impact.Solution.five
#print axioms Kasumi.Impact.Solution.ratio
