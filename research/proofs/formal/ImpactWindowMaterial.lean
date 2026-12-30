import ImpactStableMach
import ImpactReinforcedExperiment
import ImpactReinforcedSurface

/-! Only the first jet on the two continuations and the energy germ on reached solid traces enter the replacement. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

structure MaterialConditions (r : Rig) (k₀ : ℝ) (S : Material) : Prop where
  physical : Reinforced.Physical S
  large : Reinforced.weight r ≤ k₀
  solid : ∀ j, Reinforced.Fits S (Rail.layers r true j)
  germ : ∀ x ∈ domain r.d, 1 ≤ x 2 → ∀ j,
    S.W =ᶠ[𝓝 (tilt (stretchJ r j) (angle r.d x))] (Reinforced.material r k₀).W

theorem direct (h : Reinforced.weight r ≤ k₀) :
    MaterialConditions r k₀ (Reinforced.material r k₀) :=
  ⟨Reinforced.material_physical r h,h,Reinforced.layer_fits r k₀ true,
    fun _ _ _ _ => EventuallyEq.rfl⟩

theorem from_twin (h : Twin r k₀ S) : MaterialConditions r k₀ S :=
  ⟨h.physical,h.lower,Reinforced.twin_fits h true,fun _ => Reinforced.tilt_germ h⟩

theorem canonical (r : Rig) :
    MaterialConditions r (Reinforced.weight r) (Reinforced.baseline r) :=
  direct le_rfl

variable (h : MaterialConditions r k₀ S)
include h

theorem fits (b j : Bool) : Reinforced.Fits S (Rail.layers r b j) := by
  cases b
  · exact fun _ hs => False.elim (Bool.false_ne_true hs)
  exact h.solid j

theorem packet : Every (Reinforced.Fits S) (Rim.mesh r f c) :=
  Rim.extend r f c (regions r f (fun _ _ hs => False.elim (Bool.false_ne_true hs))
    (fits h)) (fun _ _ hs => False.elim (Bool.false_ne_true hs))

theorem smooth : Flow.SmoothFlux (experiment r f c S) :=
  Reinforced.smooth_mesh (packet f c h) (Rim.smooth r f c)

omit h in
theorem preserves (r : Rig) (S : Material) (q : ℝ) :
    Reinforced.Preserves S (curved r f c q) (curved r f c q) := fun _ => rfl

theorem measurable (q : ℝ) : Flow.MeasurableHeat (experiment r f c S) (curved r f c q) :=
  Reinforced.measurable (packet f c h) (preserves f c r S q) (curved_measurable f c r q)

theorem data (q : ℝ) :
    Reinforced.measure (experiment r f c S) (curved r f c q) =
      Reinforced.measure (Rim.mesh r f c) (curved r f c q) :=
  Reinforced.measure_eq (packet f c h) (preserves f c r S q)

theorem coupled (v : Models r) {A : Set X} (ha : A ⊆ Rim.domain r c) :
    Flow.CoupledLaw (experiment r f c S) (curved r f c (Stability.heat v)) A :=
  Reinforced.coupled (packet f c h) (preserves f c r S _) (curved_solution v f c ha)

theorem distribution (v : Models r) {A : Set X} (ha : A ⊆ Rim.domain r c) :
    Flow.Distribution (experiment r f c S) (curved r f c (Stability.heat v)) A :=
  Flow.distributional (smooth f c h) (coupled f c h v ha)

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.direct
#print axioms Kasumi.Impact.Atlas.Rail.Window.from_twin
#print axioms Kasumi.Impact.Atlas.Rail.Window.canonical
#print axioms Kasumi.Impact.Atlas.Rail.Window.fits
#print axioms Kasumi.Impact.Atlas.Rail.Window.packet
#print axioms Kasumi.Impact.Atlas.Rail.Window.smooth
#print axioms Kasumi.Impact.Atlas.Rail.Window.preserves
#print axioms Kasumi.Impact.Atlas.Rail.Window.measurable
#print axioms Kasumi.Impact.Atlas.Rail.Window.data
#print axioms Kasumi.Impact.Atlas.Rail.Window.coupled
#print axioms Kasumi.Impact.Atlas.Rail.Window.distribution
