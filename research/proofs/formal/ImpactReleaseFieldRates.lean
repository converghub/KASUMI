import ImpactReleaseFieldIntegral
import ImpactFieldRates

/-! Identification of the three bulk heat measures on the full box.
The liquid release contributes its variable-density drag to the first
measure. Both viscous contributions vanish there. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (φ : Bool → Scalar)

def testedSource (F : Mixture Bool → Scalar) : Scalar :=
  fun z => both fun b => φ b z * F (fieldPair d w b z) z

theorem source_measure (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, Continuous (φ b)) (F : Mixture Bool → Scalar) (f g : Scalar) (p q : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hz : ∀ B z, Interior B z → F (mirror B) z = 0)
    (hw : ∀ b A u z, F (bath d A u b) z = 2 * A.ρ * f z * p)
    (hs : ∀ b A v z, F (mirror (plate d A v b)) z =
      2 * (A.ρ / Solid.stretchRatio A v) * g z * q)
    (hm : ∀ b, IntegrableOn (fun z => φ b z * F (fanPair d b S) z) (fanRegion w) MeasureTheory.volume) :
    IntegrableOn (testedSource d w φ F) w.box MeasureTheory.volume ∧
    (∫ z in w.box, testedSource d w φ F z) = throughout w (fun a e T =>
      2 * both (fun b => distributed a e T (fun z => φ b z * f z) * p) +
      2 * both (fun b => structural a e T (fun z => φ b z * g z) * q)) +
      both (fun b => ∫ z in fanRegion w, φ b z * F (fanPair d b S) z) := by
  have rule (b : Bool) := source_rule d b (fun m z => φ b z * F m z)
    _ _ p q ((hp b).mul hf) ((hp b).mul hg)
    (fun B z hz' => by simp only [hz B z hz',mul_zero])
    (fun A u z => by simp only [hw]; ring)
    (fun A v z => by simp only [hs]; ring)
  obtain ⟨il,pl⟩ := pair_integral d w false h hn (rule false) (hm false)
  obtain ⟨ir,pr⟩ := pair_integral d w true h hn (rule true) (hm true)
  refine ⟨il.add ir,?_⟩
  unfold testedSource both
  rw [integral_add il ir,pl,pr]
  unfold throughout early fanRegion bulk
  ring

theorem fan_drag (b : Bool) :
    (fun z => φ b z * drag (fanPair d b S) z) =
      fun z => 2 * (φ b z * (fanDensity S.water.post S.water.v S.depth S.arrive z *
        drift d (z 0)^2)) := by
  funext z
  simp only [drag,fanPair,Fintype.sum_bool,drag_heat,fanDensity]
  ring

theorem fan_loss (b i : Bool) (z : X) : loss (fanPair d b S) i z = 0 := by
  simp only [loss,fanPair,system,viscous,ite_self,Finset.sum_const_zero]

theorem measure_drag (h : S.Oriented) (hn : Expanding S) (hp : ∀ b, Continuous (φ b)) :
    IntegrableOn (testedSource d w φ drag) w.box MeasureTheory.volume ∧
    (∫ z in w.box, testedSource d w φ drag z) = throughout w (fun a e => dragLoss d a e φ) +
      middleDrag d w φ := by
  have hm (b : Bool) :
      IntegrableOn (fun z => φ b z * drag (fanPair d b S) z) (fanRegion w) MeasureTheory.volume := by
    rw [fan_drag,fanRegion,(positions hn).1,(positions hn).2]
    exact (drag_integrable d S.water.post S.water.v S.depth S.arrive
      (S.water.range S.load) hn (hp b) w.finish).const_mul _
  have k := source_measure d w φ h hn hp drag (fun z => drift d (z 0)^2) 1 1 0
    ((drift_smooth d).continuous.pow 2) continuous_const
    (fun _ _ _ => by simp [drag,PhaseDrag.heat,mirror])
    (fun b A u z => by simp only [drag,Fintype.sum_bool,wet_drag]; ring)
    (fun _ _ _ _ => by simp [drag,PhaseDrag.heat,mirror]) hm
  have he (b : Bool) : (∫ z in fanRegion w, φ b z * drag (fanPair d b S) z) =
      2 * fanDrag d S.water.post S.water.v S.depth S.arrive w.finish
        (S.water.delta S.load) (φ b) := by
    rw [fan_drag,fanRegion,(positions hn).1,(positions hn).2,integral_const_mul]
    rfl
  simpa only [throughout,early,dragLoss,middleDrag,both,he,mul_zero,mul_one,add_zero,mul_add] using k

theorem fan_loss_integrable (b i : Bool) :
    IntegrableOn (fun z => φ b z * loss (fanPair d b S) i z) (fanRegion w) MeasureTheory.volume := by
  simp only [fan_loss,mul_zero]
  exact integrable_zero _ _ _

theorem measure_liquid (h : S.Oriented) (hn : Expanding S) (hp : ∀ b, Continuous (φ b)) :
    IntegrableOn (testedSource d w φ (fun m => loss m false)) w.box MeasureTheory.volume ∧
    (∫ z in w.box, testedSource d w φ (fun m => loss m false) z) =
      throughout w (fun a e => liquidLoss d a e φ) := by
  have k := source_measure d w φ h hn hp (fun m => loss m false) 1 1 (fluidRate d) 0
    continuous_const continuous_const
    (fun _ _ hB => by simp [loss,mirror,hB.loss])
    (fun b A u z => by
      simp only [loss,Fintype.sum_bool,bath,wet_loss,Pi.one_apply,mul_one]
      simp [wet,two_mul,add_mul])
    (fun _ _ _ _ => by simp [loss,mirror,plate])
    (fun b => fan_loss_integrable d w φ b false)
  simpa only [throughout,early,liquidLoss,both,fan_loss,integral_zero,Pi.one_apply,
    mul_zero,mul_one,add_zero] using k

theorem measure_solid (h : S.Oriented) (hn : Expanding S) (hp : ∀ b, Continuous (φ b)) :
    IntegrableOn (testedSource d w φ (fun m => loss m true)) w.box MeasureTheory.volume ∧
    (∫ z in w.box, testedSource d w φ (fun m => loss m true) z) =
      throughout w (fun a e => solidLoss d a e φ) := by
  have k := source_measure d w φ h hn hp (fun m => loss m true) 1 1 0 (solidRate d)
    continuous_const continuous_const
    (fun _ _ hB => by simp [loss,mirror,hB.loss])
    (fun _ _ _ _ => by simp [loss,bath,wet])
    (fun b A v z => by
      simp only [loss,Fintype.sum_bool,mirror,plate_loss,Pi.one_apply,mul_one]
      simp [plate,two_mul,add_mul])
    (fun b => fan_loss_integrable d w φ b true)
  simpa only [throughout,early,solidLoss,both,fan_loss,integral_zero,Pi.one_apply,
    mul_zero,mul_one,zero_add,add_zero] using k

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.source_measure
#print axioms Kasumi.Impact.Film.Release.fan_drag
#print axioms Kasumi.Impact.Film.Release.fan_loss
#print axioms Kasumi.Impact.Film.Release.measure_drag
#print axioms Kasumi.Impact.Film.Release.fan_loss_integrable
#print axioms Kasumi.Impact.Film.Release.measure_liquid
#print axioms Kasumi.Impact.Film.Release.measure_solid
