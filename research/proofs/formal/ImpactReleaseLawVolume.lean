import ImpactReleaseLawPositive

/-! Write the joined law as one physical volume integral and two
surface functionals. The latter are the shock and slip terms. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge MeasureTheory
open Kasumi.Impact.Film.Second (InteriorTest totalFront)

variable (d : Setup) {S : Stack} (w : Window S) (φ : Bool → Scalar)

def pairing : Scalar := fun z => four fun b i => work (φ b) (flux d w b i) z

def source : Scalar := fun z => four fun b i => φ b z * rate d w b i z

theorem four_integral (f : Bool → Bool → Scalar)
    (h : ∀ b i, IntegrableOn (f b i) w.box MeasureTheory.volume) :
    IntegrableOn (fun z => four fun b i => f b i z) w.box MeasureTheory.volume ∧
    (∫ z in w.box, four fun b i => f b i z) = four fun b i => ∫ z in w.box, f b i z := by
  have ha := (h false false).add (h false true)
  have hb := (h true false).add (h true true)
  refine ⟨ha.add hb,?_⟩
  have e := integral_add ha hb
  simp only [Pi.add_apply] at e
  unfold four both
  rw [e,integral_add (h false false) (h false true),integral_add (h true false) (h true true)]

variable (ho : S.Oriented) (hn : Expanding S) (ht : d.start ≤ w.start)
include ho hn ht

theorem pairing_integral (hp : ∀ j, ContDiff ℝ 1 (φ j)) :
    IntegrableOn (pairing d w φ) w.box MeasureTheory.volume ∧
    (∫ z in w.box, pairing d w φ z) = testing d w φ :=
  four_integral w (fun b i => work (φ b) (flux d w b i))
    (fun b i => (integrable d w b i ho hn ht (hp b)).1)

theorem source_integral (hp : ∀ j, ContDiff ℝ 1 (φ j)) :
    IntegrableOn (source d w φ) w.box MeasureTheory.volume ∧
    (∫ z in w.box, source d w φ z) = totalVolume d w φ :=
  four_integral w (fun b i z => φ b z * rate d w b i z)
    (fun b i => (integrable d w b i ho hn ht (hp b)).2)

theorem volume_balance (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ) :
    IntegrableOn (fun z => pairing d w φ z + source d w φ z) w.box MeasureTheory.volume ∧
    (∫ z in w.box, pairing d w φ z + source d w φ z) +
      totalFront w φ + totalJoint d w φ = last d w φ - first d w φ + outside d w φ := by
  obtain ⟨hi,hx⟩ := pairing_integral d w φ ho hn ht hp
  obtain ⟨hj,hy⟩ := source_integral d w φ ho hn ht hp
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,hx,hy,←balance d w φ ho hn ht hp hc,generated]
  ring

theorem measured_balance (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ)
    (hs : InteriorTest w φ) :
    (∫ z in w.box, pairing d w φ z) + ∑ k, entries d w φ k = 0 := by
  rw [(pairing_integral d w φ ho hn ht hp).2,sum_entries d w φ ho hn ht hp]
  exact interior_balance d w φ ho hn ht hp hc hs

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.four_integral
#print axioms Kasumi.Impact.Film.Release.Second.pairing_integral
#print axioms Kasumi.Impact.Film.Release.Second.source_integral
#print axioms Kasumi.Impact.Film.Release.Second.volume_balance
#print axioms Kasumi.Impact.Film.Release.Second.measured_balance
