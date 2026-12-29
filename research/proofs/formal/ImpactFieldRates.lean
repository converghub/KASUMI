import ImpactFieldIntegral

/-! Each bulk heating mechanism is integrated on the selected physical
mixture. The fixed-box integrals agree separately with the three tested
sources in the slab balance. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (φ : Bool → Scalar)

def testedSource (F : Mixture Bool → Scalar) : Scalar :=
  fun z => both fun b => φ b z * F (fieldPair d w b z) z

theorem source_rule (b : Bool) (F : Mixture Bool → Scalar) (f g : Scalar) (p q : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hz : ∀ B z, Interior B z → F (mirror B) z = 0)
    (hw : ∀ A u z, F (bath d A u b) z = 2 * A.ρ * f z * p)
    (hs : ∀ A v z, F (mirror (plate d A v b)) z =
      2 * (A.ρ / Solid.stretchRatio A v) * g z * q) :
    PairIntegral d b F (fun a e T =>
      2 * (distributed a e T f * p + structural a e T g * q)) := by
  constructor
  · intro a e R hR
    have he : (fun z => F (mirror (R.atPoint z)) z) =ᵐ[volume.restrict
        (region a e R.west R.east)] (fun _ => 0) := by
      filter_upwards [Apex.ae_region (Row.ordered hR)] with z h
      exact hz _ z (row_interior hR h.2 h.1)
    refine ⟨(integrable_zero _ _ _).congr he.symm,?_⟩
    rw [bulk,integral_congr_ae he,integral_zero]
    simp only [distributed,structural,water,steel,zero_mul,add_zero,mul_zero]
  · intro a e l r ho A u
    rw [show F (bath d A u b) = fun z => 2 * A.ρ * f z * p from funext (hw A u)]
    refine ⟨((continuous_const.mul hf).mul continuous_const).continuousOn.integrableOn_compact
      (region_compact ho),?_⟩
    simp only [distributed,structural,water,steel,bulk,integral_mul_const,integral_const_mul]
    ring
  · intro a e l r ho A v _
    rw [show F (mirror (plate d A v b)) = fun z =>
      2 * (A.ρ / Solid.stretchRatio A v) * g z * q from funext (hs A v)]
    refine ⟨((continuous_const.mul hg).mul continuous_const).continuousOn.integrableOn_compact
      (region_compact ho),?_⟩
    simp only [distributed,structural,water,steel,bulk,integral_mul_const,integral_const_mul]
    ring
  intro a e L R c r
  simp only [distributed,structural,water,steel]
  ring

theorem source_measure (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ b, Continuous (φ b)) (F : Mixture Bool → Scalar) (f g : Scalar) (p q : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hz : ∀ B z, Interior B z → F (mirror B) z = 0)
    (hw : ∀ b A u z, F (bath d A u b) z = 2 * A.ρ * f z * p)
    (hs : ∀ b A v z, F (mirror (plate d A v b)) z =
      2 * (A.ρ / Solid.stretchRatio A v) * g z * q) :
    IntegrableOn (testedSource d w φ F) w.box volume ∧
    (∫ z in w.box, testedSource d w φ F z) = timeline w (fun a e T =>
      2 * both (fun b => distributed a e T (fun z => φ b z * f z) * p) +
      2 * both (fun b => structural a e T (fun z => φ b z * g z) * q)) := by
  have rule (b : Bool) := source_rule d b (fun m z => φ b z * F m z)
    _ _ p q ((hp b).mul hf) ((hp b).mul hg)
    (fun B z hz' => by simp only [hz B z hz',mul_zero])
    (fun A u z => by simp only [hw]; ring)
    (fun A v z => by simp only [hs]; ring)
  obtain ⟨il,pl⟩ := pair_integral d w false h hn (rule false)
  obtain ⟨ir,pr⟩ := pair_integral d w true h hn (rule true)
  refine ⟨il.add ir,?_⟩
  unfold testedSource both
  rw [integral_add il ir,pl,pr]
  unfold timeline
  ring

theorem measure_drag (h : S.Oriented) (hn : Nonexpanding S) (hp : ∀ b, Continuous (φ b)) :
    IntegrableOn (testedSource d w φ drag) w.box volume ∧
    (∫ z in w.box, testedSource d w φ drag z) = timeline w (fun a e => dragLoss d a e φ) := by
  have k := source_measure d w φ h hn hp drag (fun z => drift d (z 0)^2) 1 1 0
    ((drift_smooth d).continuous.pow 2) continuous_const
    (fun _ _ _ => by simp [drag,PhaseDrag.heat,mirror])
    (fun b A u z => by simp only [drag,Fintype.sum_bool,wet_drag]; ring)
    (fun _ _ _ _ => by simp [drag,PhaseDrag.heat,mirror])
  simpa only [timeline,dragLoss,both,mul_zero,mul_one,add_zero] using k

theorem measure_liquid (h : S.Oriented) (hn : Nonexpanding S) (hp : ∀ b, Continuous (φ b)) :
    IntegrableOn (testedSource d w φ (fun m => loss m false)) w.box volume ∧
    (∫ z in w.box, testedSource d w φ (fun m => loss m false) z) =
      timeline w (fun a e => liquidLoss d a e φ) := by
  have k := source_measure d w φ h hn hp (fun m => loss m false) 1 1 (fluidRate d) 0
    continuous_const continuous_const
    (fun _ _ hB => by simp [loss,mirror,hB.loss])
    (fun b A u z => by
      simp only [loss,Fintype.sum_bool,bath,wet_loss,Pi.one_apply,mul_one]
      simp [wet,two_mul,add_mul])
    (fun _ _ _ _ => by simp [loss,mirror,plate])
  simpa only [timeline,liquidLoss,both,Pi.one_apply,mul_zero,mul_one,add_zero] using k

theorem measure_solid (h : S.Oriented) (hn : Nonexpanding S) (hp : ∀ b, Continuous (φ b)) :
    IntegrableOn (testedSource d w φ (fun m => loss m true)) w.box volume ∧
    (∫ z in w.box, testedSource d w φ (fun m => loss m true) z) =
      timeline w (fun a e => solidLoss d a e φ) := by
  have k := source_measure d w φ h hn hp (fun m => loss m true) 1 1 0 (solidRate d)
    continuous_const continuous_const
    (fun _ _ hB => by simp [loss,mirror,hB.loss])
    (fun _ _ _ _ => by simp [loss,bath,wet])
    (fun b A v z => by
      simp only [loss,Fintype.sum_bool,mirror,plate_loss,Pi.one_apply,mul_one]
      simp [plate,two_mul,add_mul])
  simpa only [timeline,solidLoss,both,Pi.one_apply,mul_zero,mul_one,zero_add] using k

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.source_rule
#print axioms Kasumi.Impact.Film.source_measure
#print axioms Kasumi.Impact.Film.measure_drag
#print axioms Kasumi.Impact.Film.measure_liquid
#print axioms Kasumi.Impact.Film.measure_solid
