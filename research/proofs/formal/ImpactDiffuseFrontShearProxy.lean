import ImpactDiffuseFrontShearPotentialBalance
import ImpactDiffuseFrontShearPoint

/-!
A local proxy for calorimetric heat from the one-sided temperature and potential vorticity. It
is exact for the baseline material. A campaign can certify its validity across
indistinguishable materials precisely at inspected mixed points.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

variable {w : Medium} (D : Regime) (T : Campaign w) (hw : D.toMedium = w)
variable (P : Waves) (x : X)

include hw in
theorem proxy_iff (hx : OnPlane D x) (ho : incident D P (x 0) ≠ 0) :
    (∀ G, Common D.toMedium G → result T G = result T (energy D) →
      frontHeat D G (x 2) = pvEstimate D P x) ↔ hiddenState D (x 2) ∈ sites T := by
  rw [baseline_estimate D P x hx ho]
  exact campaign_point_iff D T hw _

include hw in
theorem pulse_proxy_iff (b Ω ε : ℝ) (he : 0 < ε) (ho : Ω ≠ 0) (hx : OnPlane D x) :
    (∀ G, Common D.toMedium G → result T G = result T (energy D) →
      frontHeat D G (x 2) = pvEstimate D (passing D b Ω ε) x) ↔
      hiddenState D (x 2) ∈ sites T := by
  apply proxy_iff D T hw _ _ hx
  rw [curl_input D b Ω ε _ he]
  exact mul_ne_zero ho (window _).1.ne'

include hw in
theorem proxy_failure {n : ℕ} (X₀ : Fin n → X) (P₀ : Fin n → Waves)
    (hi : Function.Injective (fun i => X₀ i 2))
    (ht : ∀ i, OnPlane D (X₀ i)) (ho : ∀ i, incident D (P₀ i) (X₀ i 0) ≠ 0)
    (hp : ∀ i, hiddenState D (X₀ i 2) ∉ sites T) :
    ∀ᶠ u : Fin n → ℝ in 𝓝 0, ∃ G,
      Common D.toMedium G ∧ result T G = result T (energy D) ∧
      ∀ i, frontHeat D G (X₀ i 2) - pvEstimate D (P₀ i) (X₀ i) = u i ∧
        frontWork D G (X₀ i 2) = D.work - u i := by
  filter_upwards [independent_points D T hw _ hi isOpen_univ (fun _ => mem_univ _) hp]
    with u hu
  obtain ⟨G,hg,hr,_,hs⟩ := hu
  refine ⟨G,hg,hr,fun i => ⟨?_,(hs i).2⟩⟩
  rw [baseline_estimate D _ _ (ht i) (ho i),(hs i).1,add_sub_cancel_left]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.proxy_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_proxy_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.proxy_failure
