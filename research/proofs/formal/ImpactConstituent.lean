import ImpactStreamJoint

/-! Weak equations of each constituent on the whole physical box,
including both encounters, both strips and the forces before summing.
The two test functions on the strips need only agree at their seam. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (i : Bool) (j : Channel) (φ : Bool → Scalar)

def streamTest : Scalar := fun z => both fun b => Wedge.work (φ b) (streamFlux d w b i j) z
def streamLoad : Scalar := fun z => both fun b => streamBulk d w b i j (φ b) z
def streamSurface :=
  (both fun b => stripFront d w b i (φ b)) + slip d w φ / 2

theorem constituent (h : S.Oriented) (hp : ∀ r, ContDiff ℝ 1 (φ r)) (hc : Joined φ)
    (hs : OuterZero w φ) :
    IntegrableOn (streamTest d w i j φ) w.box volume ∧
    IntegrableOn (streamLoad d w i j φ) w.box volume ∧
    (∫ z in w.box, streamTest d w i j φ z) + (∫ z in w.box, streamLoad d w i j φ z) +
      j.weight * streamSurface d w i φ = 0 := by
  have p (b : Bool) := (stream_work d w b i j h (hp b)).1
  have q (b : Bool) := (stream_body d w b i j h (hp b)).1
  refine ⟨(p false).add (p true),(q false).add (q true),?_⟩
  simp only [streamTest,streamLoad,streamSurface,both]
  rw [integral_add (p false) (p true),integral_add (q false) (q true)]
  linear_combination strip_zero d w false i j h hp hs + strip_zero d w true i j h hp hs -
    stream_seam d w i j h hp hc

theorem conserved_stream (h : S.Oriented) (hp : ∀ r, ContDiff ℝ 1 (φ r)) (hc : Joined φ)
    (hs : OuterZero w φ) :
    (∫ z in w.box, streamTest d w i .density φ z) = 0 ∧
    (∀ l, (∫ z in w.box, streamTest d w i (.impulse l) φ z) =
      ∫ z in w.box, both fun b => φ b z * resistance (pair d w b z) z i l) ∧
    (∫ z in w.box, streamTest d w i .energy φ z) +
      (∫ z in w.box, both fun b => φ b z * energySource (pair d w b z) z i) = 0 := by
  have k (j : Channel) := (constituent d w i j φ h hp hc hs).2.2
  refine ⟨?_,fun l => ?_,?_⟩
  · simpa [streamLoad,both,streamBulk,streamSource,Channel.weight] using k .density
  · have e := k (.impulse l)
    have eqn : streamLoad d w i (.impulse l) φ =
        fun z => -(both fun b => φ b z * resistance (pair d w b z) z i l) := by
      funext z
      simp only [streamLoad,streamBulk,streamSource,both]
      ring
    rw [eqn,integral_neg,show (Channel.impulse l).weight = 0 from rfl,zero_mul,add_zero,←sub_eq_add_neg,sub_eq_zero] at e
    exact e
  simpa only [streamLoad,streamBulk,streamSource,Channel.weight,zero_mul,add_zero] using k .energy

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.constituent
#print axioms Kasumi.Impact.Solution.conserved_stream
