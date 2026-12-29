import ImpactPopulationFlow
import ImpactPopulationTransport
import ImpactAtlasSaturation

/-! Pushforward by the downstream volume and upstream entropy, with surface area, mass flux and sensor weight. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {p : Mesh I} {A : Set X}
variable {J : Loads I} {C : Face I → I → Site}
variable {S : Set Plane} {t : ℝ} {F G H : Plane → ℝ}
variable {φ : Scalar}

def carrierMass (C : Face I → I → Site) (g : Graph) (l r : Mesh I) (φ : Scalar)
    (i : I) (y : Vec) := |(C (meet g l r y) i).mass| * φ (face g y)

def corner (C : Face I → I → Site) (g : Graph) (l r : Mesh I) (i : I) (y : Vec) :=
  (C (meet g l r y) i).state

def captured (C : Face I → I → Site) (g : Graph) (l r : Mesh I) (φ : Scalar) :=
  ∑ i, transport (carrierMass C g l r φ i) (corner C g l r i)

def population (C : Face I → I → Site) : Mesh I → Scalar → Measure Plane
  | .leaf _, _ => 0
  | .split g l r, φ =>
    population C l ((side g (-1)).indicator φ) + population C r ((side g 1).indicator φ) +
      captured C g l r φ

def traceable (C : Face I → I → Site) : Mesh I → Prop
  | .leaf _ => True
  | .split g l r => traceable C l ∧ traceable C r ∧
      ∀ i, Nice (fun y => (C (meet g l r y) i).mass) ∧ Measurable (corner C g l r i)

structure Window (φ : Scalar) : Prop where
  nice : Nice φ
  finite : HasCompactSupport φ
  nonneg : 0 ≤ φ

theorem restrict_window (h : Window φ) (g : Graph) (u : ℝ) :
    Window ((side g u).indicator φ) :=
  ⟨h.nice.restrict (side_open g u).measurableSet,support_indicator h.finite _,
    Set.indicator_nonneg (fun x _ => h.nonneg x)⟩

omit [Fintype I] in
theorem carriers {g : Graph} {l r : Mesh I} (hm : traceable C (.split g l r)) (hp : Window φ)
    (i : I) :
    Integrable (carrierMass C g l r φ i) ∧ Measurable (carrierMass C g l r φ i) ∧
    (∀ y, 0 ≤ carrierMass C g l r φ i y) ∧ Measurable (corner C g l r i) := by
  obtain ⟨h,h'⟩ := hm.2.2 i
  exact ⟨area_able g (nice_abs h) hp.nice hp.finite,
    (nice_abs h).meas.mul (hp.nice.meas.comp (face_cont g).measurable),
    fun _ => mul_nonneg (abs_nonneg _) (hp.nonneg _),h'⟩

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.restrict_window
#print axioms Kasumi.Impact.Atlas.Calorimetry.carriers
