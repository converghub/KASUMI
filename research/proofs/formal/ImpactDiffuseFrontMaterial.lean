import ImpactDiffuseFrontMach
import ImpactDiffuseFrontEntropy
import ImpactDiffuseFrontHistory

/-!
Material realizability at every point of the shock. Both contributions are strictly positive
and coincide with the physical caloric split for the chosen common equation of state.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry (law)
open Crossing (ν)

def frontWork (D : Regime) (G : Plane → ℝ) (y : ℝ) :=
  D.work + D.m*(G - energy D) (hiddenState D y)
def frontHeat (D : Regime) (G : Plane → ℝ) (y : ℝ) :=
  D.heating - D.m*(G - energy D) (hiddenState D y)

variable (D : Regime) {G : Plane → ℝ} (hg : law (experiment D) G) (x : X)

theorem transfer :
    Interface.SolidFront (body D false) (body D true) x ν D.speed (alternative hg)
      (ent D false (x 2)) (ent D true (x 2)) :=
  Interface.Germ.transfer_front (shock D x)
    (Calorimetry.tagged_match (stable D) hg one_pos (encode_trace D false x))
    (Calorimetry.tagged_match (stable D) hg one_pos (encode_trace D true x))

theorem physical_pair :
    Interface.isentropic (body D false) (body D true) x ν D.speed (alternative hg)
        (ent D false (x 2)) (ent D true (x 2)) = frontWork D G (x 2) ∧
    Interface.heating (body D false) (body D true) x ν D.speed (alternative hg)
        (ent D false (x 2)) (ent D true (x 2)) = frontHeat D G (x 2) := by
  have he := Calorimetry.gain (c:=1) (stable D) (fun p hp => (hg.stable p hp).1) one_pos
    (shock D x) (transfer D hg x)
  change Calorimetry.split _ _ _ _ _ _ _ _ (alternative hg) =
    Calorimetry.move (Calorimetry.split _ _ _ _ _ _ _ _ (caloric D)) _ at he
  rw [split_rates,mixed_coordinate] at he
  simpa only [Calorimetry.split,Flow.physical,rates,Calorimetry.move,one_mul,
    Flow.Rates.mk.injEq,true_and,and_true,frontWork,frontHeat] using he

theorem fixed_total (y : ℝ) : frontWork D G y + frontHeat D G y = D.input := by
  rw [frontWork,frontHeat,Regime.input]
  ring

include hg in
theorem front_positive (y : ℝ) : 0 < frontHeat D G y := by
  let z : X := ![0,0,y,0]
  change 0 < frontHeat D G (z 2)
  rw [←(physical_pair D hg z).2]
  simp only [Interface.heating,flow_rate,if_pos D.m_pos.le,specific]
  exact mul_pos D.m_pos (sub_pos.mpr ((alternative hg).increases _ (stretch_pos D true) (warming D _)))

include hg in
theorem work_positive (y : ℝ) : 0 < frontWork D G y := by
  let z : X := ![0,0,y,0]
  let p := station D false y
  have hp : p ∈ positive := stretch_pos D false
  have hq : hiddenState D y ∈ positive := (unseen D y).1
  have ht : D.r⁻¹ < 1 := (inv_lt_one₀ D.r_pos).mpr D.r_gt
  have hn : p ≠ hiddenState D y := fun he => ht.ne' (congrArg (fun q : Plane => q 0) he)
  have he := strict_support positive_convex (fun q hq => (hg.stable q hq).1) hp hq hn
  rw [tangent_plane,show hiddenState D y 1 - p 1 = 0 from sub_self _,mul_zero,add_zero] at he
  have hpos : 0 < pval G p := neg_pos.mpr (hg.stable p hp).1.gradient.1
  have hneg : hiddenState D y 0 - p 0 < 0 := sub_neg.mpr ht
  have hineq : G p < G (hiddenState D y) := by
    linarith only [he,mul_neg_of_pos_of_neg hpos hneg]
  change 0 < frontWork D G (z 2)
  rw [←(physical_pair D hg z).1]
  simp only [Interface.isentropic,flow_rate,if_pos D.m_pos.le,specific,
    alternative,Rail.Stability.tagged,Rail.Stability.encode,mul_one]
  exact mul_pos D.m_pos (sub_pos.mpr hineq)

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.transfer
#print axioms Kasumi.Impact.Atlas.DiffuseFront.physical_pair
#print axioms Kasumi.Impact.Atlas.DiffuseFront.fixed_total
#print axioms Kasumi.Impact.Atlas.DiffuseFront.front_positive
#print axioms Kasumi.Impact.Atlas.DiffuseFront.work_positive
