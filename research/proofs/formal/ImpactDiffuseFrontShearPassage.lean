import ImpactDiffuseFrontShearReconstruction
import ImpactDiffuseFrontShearCertificate

/-!
The passing pulse has nonzero signed flux and mechanical power in addition to nonzero curl. It
is an elastic shear wave with planar vorticity, uniform in the two transverse spatial
coordinates. It is not a localized three-dimensional vortex tube.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

variable (D : Regime) (b Ω ε : ℝ) (he : 0 < ε) (ho : Ω ≠ 0)

structure Passage (P : Waves) : Prop where
  certified : ∀ G, Common D.toMedium G → Certified D P G
  small : ∀ j x, |(body D P j).F x 2 0| < ε ∧ |(body D P j).v x 2| < D.c*(ε/2)
  laboratory_range : ∀ x, DiffuseFront.laboratory D ≤ laboratory D P x ∧
    laboratory D P x < DiffuseFront.laboratory D + ε/6
  center : ∀ j x, OnPlane D x → x 0 = b →
    curl (body D P false) x 1 = Ω ∧ curl (body D P true) x 1 = D.r*Ω ∧
    throughput D P j x = slow D*Ω ∧ laboratory D P x = DiffuseFront.laboratory D
  pulse : ∀ j x, |curl (body D P j) x 1| ≤ (stretchX D j)⁻¹ * |Ω| ∧
    (|curl (body D P j) x 1| = (stretchX D j)⁻¹ * |Ω| ↔
      x 1 = position D j (slow D) b (x 0))
  through : ∀ j x, OnPlane D x → throughput D P j x ≠ 0 ∧
    0 < increment D P j x D.speed ∧
    |curl (body D P false) x 1| < |curl (body D P true) x 1| ∧
    |pv D P false x|/5 < |pv D P true x| ∧ |pv D P true x| < |pv D P false x|/3
  source : Weak (readout (halves D) (potentialCurrent D P))
    (area (Curved.shock D.speed) (potentialSource D P))
  source_sign : ∀ t u a c d e : ℝ, t < u → a < c → d < e →
    0 < Ω * ∫ y in box t u a c d e, potentialSource D P y
  weighted : Weak (readout (halves D) (temperatureCurrent D P)) 0

include he ho in
theorem pulse_passage : Passage D b Ω ε (passing D b Ω ε) := by
  refine ⟨fun G hg => hg D rfl _,fun j x => pulse_fields D b Ω ε j x he,
    fun x => pulse_mach D b Ω ε x he,fun j x => at_center D b Ω ε j x he,
    fun j x => peak_location D b Ω ε j x he ho,fun j x hx => ?_,
    potential_weak D _,fun t u a c d e ht ha hd =>
      pulse_integral D t a c d e u ht ha hd b Ω ε he ho,temperature_weak D _⟩
  have hω := everywhere_rotating D b Ω ε false x he ho
  exact ⟨through_nonzero D b Ω ε j x he ho hx,positive_excess D b Ω ε j x he hx,
    strict_gain D _ x hx hω,pv_attenuation D _ x hx (by rwa [←upstream D _ x hx])⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_passage
