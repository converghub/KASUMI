import ImpactPopulationIntegrable

/-! Order of charges for proper sensor readings. Integrability is proved before using monotonicity. -/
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

omit [Fintype I] in
theorem surface_le {U V : Face I → ℝ} (hu : charged U p φ) (hv : charged V p φ)
    (hc : OnEdges (fun e => U e ≤ V e) p A) (hs : Function.support φ ⊆ A) (hp : 0 ≤ φ) :
    surface p U φ ≤ surface p V φ := by
  induction p generalizing A φ with
  | leaf => simp [surface_leaf]
  | split g l r il ir =>
    rw [OnEdges] at hc
    rw [surface_split,surface_split]
    apply add_le_add (add_le_add (il hu.1 hv.1 hc.1 (inside hs)
      (Set.indicator_nonneg fun x _ => hp x)) (ir hu.2.1 hv.2.1 hc.2.1 (inside hs)
      (Set.indicator_nonneg fun x _ => hp x)))
    apply integral_mono_ae hu.2.2 hv.2.2
    filter_upwards [hc.2.2] with y hy
    by_cases he : face g y ∈ A
    · exact mul_le_mul_of_nonneg_right (hy he) (hp _)
    simp [if_outside hs he]

theorem is_charged {E : Experiment I} (s : Sensor E)
    (hi : IntegrableOn (G-E.F) positive (recorded E s.φ)) :
    charged (front (loads E G)) E.p s.φ := by
  rw [loads,shock_source]
  exact affordable (paid E.regular.front (sensing s)) E.trace (sensing s)
    (hi.integrable_indicator positive_open.measurableSet) (-1)

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.surface_le
#print axioms Kasumi.Impact.Atlas.Calorimetry.is_charged
