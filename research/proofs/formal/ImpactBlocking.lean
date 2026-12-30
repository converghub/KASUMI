import ImpactBlockingSign
import ImpactBlockingFour
import ImpactBlockingRectangle
import ImpactBlockingScalar
import ImpactBlockingThree
import ImpactBlockingSix

/-! Sharp heat recovery at a hidden state in a finite capped caloric table.

* 'alternative' and 'obstruction_over' give a three-clause certificate
  on the entire price plane. 'complete' gives its integer version.
* 'verdict' uses a single integer width ticket in both branches.
  Positive width yields the exact minimax risk given pressure and temperature.
* 'Robust.heat_best' treats additive convex observation uncertainty.
  'Two.sharp' through 'Six.sharp' illustrate distinct support thresholds.
* 'FourSite.binomial' bounds deterministic exchanges. 'Outer.linear'
  bounds expected row visits for a two-stage sampling scheme. 'outer_checked'
  links accepted samples to certificates for the original integer table. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

theorem verdict (ha : CappedCheck.check D t data = true)
    (hu : CappedCheck.hidden data l r = true) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let A := table D data
    let t' := value D t
    let p' := value D p
    let q' := value D q
    ∃ c, check D t p q data l r c = true ∧
      (Surd.contradictionTest D t p q data l r c.support = true ↔ c.point.U ≤ 0) ∧
      ((∃ F, screened t' (target A l r) p' q' F ∧ Reads A F) ↔ 0 < c.point.U) ∧
      (0 < c.point.U →
        let g := heatEstimator D t p q data l r c
        let radius := scoreOf c / 2
        0 < radius ∧ HeatRisk t' p' q' A l r (predict g) radius ∧
          ∀ B, (∃ f, HeatRisk t' p' q' A l r f B) ↔ radius ≤ B) := by
  have ht0 := ha
  rw [CappedCheck.check,Bool.and_eq_true,Bool.and_eq_true] at ht0
  obtain ⟨hD,ht⟩ := of_decide_eq_true ht0.1.1
  obtain ⟨c,h⟩ := certificate_exists hD ht p q data l r
  exact ⟨c,h,rejection h,positive_iff ha hu hp hq h,report ha hu hp hq h⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.verdict
