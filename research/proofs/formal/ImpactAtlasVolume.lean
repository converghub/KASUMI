import ImpactAtlasClosed
import ImpactAtlasEstimate

/-! Every phase equation and all five thermal channels on the same moving cell. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

open Flow
variable {ws : List Wall}

theorem unit_support : Function.support (unit ws) ⊆ cell ws := by
  intro x hx
  exact by_contra fun h => hx (indicator_of_not_mem h _)

theorem unit_nice (ws : List Wall) : Nice (unit ws) :=
  (nice (continuous_const (y := (1:ℝ)))).restrict (cell_open ws).measurableSet

theorem unit_compact (hk : IsCompact (closure (cell ws))) : HasCompactSupport (unit ws) :=
  hk.of_isClosed_subset isClosed_closure (closure_mono unit_support)

theorem unit_nonneg (ws : List Wall) : 0 ≤ unit ws := by
  intro x
  by_cases hx : x ∈ cell ws <;> simp [unit,hx]

variable {I : Type} [Fintype I] {p : Mesh I} {J : Loads I}

theorem phase_flux (hk : IsCompact (closure (cell ws))) (hc : SmoothFlux p)
    (h : CoupledLaw p J (cell ws)) (i : I) (q : Qty) :
    net p (flux i q) ws (fun _ => 1) = account (source i q) (rhs J i q) p (unit ws) := by
  rw [exact_flux (hc i q) hk]
  exact account_congr (phase_data (localized h) (edges_mono h.2 (fun _ he => he.1)) i q)
    unit_support

theorem five_flux (hk : IsCompact (closure (cell ws))) (hc : SmoothFlux p)
    (h : CoupledLaw p J (cell ws)) (hm : MeasurableHeat p J) :
    net p current ws (fun _ => 1) - work p J (unit ws) = ∑ i, heats p J (unit ws) i ∧
      ∀ i, 0 ≤ heats p J (unit ws) i := by
  refine ⟨?_,five_nonneg h unit_support (unit_nonneg ws)⟩
  rw [exact_flux (smooth_heat hc) hk,account_congr (data_heat h) unit_support,
    five_terms hm (unit_nice ws) (unit_compact hk),add_sub_cancel_left]

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.unit_support
#print axioms Kasumi.Impact.Atlas.Control.unit_nice
#print axioms Kasumi.Impact.Atlas.Control.unit_compact
#print axioms Kasumi.Impact.Atlas.Control.unit_nonneg
#print axioms Kasumi.Impact.Atlas.Control.phase_flux
#print axioms Kasumi.Impact.Atlas.Control.five_flux
