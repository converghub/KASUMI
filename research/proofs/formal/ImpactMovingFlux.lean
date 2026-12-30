import ImpactMovingSharp
import ImpactMovingJump

/-! Transform each boundary flux, including total energy and all nine
strain components. The cell may be given by any list of walls cutting
out the transformed domain, even in a different order. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set Control
open Flow (Qty)

variable (c : Vec) {I : Type} {p : Flow.Mesh I} {ws vs : List Wall}

theorem flux_account (hp : Spatial p) (hc : Flow.SmoothFlux p) (i : I) (q : Qty)
    {φ : Scalar} (ht : Nice φ) (hk : HasCompactSupport φ) :
    account (density (Flow.flux i q)) (jump (Flow.flux i q)) (mesh c p) (φ ∘ pull c) =
      mix c q (fun r => account (density (Flow.flux i r)) (jump (Flow.flux i r)) p φ) := by
  have hv (r : Qty) := density_nice (hc i r)
  have hf (r : Qty) := jump_nice (hc i r)
  have he : Every Flow.smooth_all p := Flow.every_all fun j => Flow.every_all fun k => hc j k
  rw [←mix_account c hv hf ht hk q]
  exact account_mesh c hp (every_mono he fun _ hm x => density_mix c q i hm x)
    (fun _ => jump_mix c q i) φ

theorem unit_cell (hs : cell vs = pull c ⁻¹' cell ws) : unit vs = unit ws ∘ pull c := by
  rw [unit,hs]
  exact restrict_pull c _ (fun _ => 1)

theorem net_mix (hp : Spatial p) (hc : Flow.SmoothFlux p)
    (hs : cell vs = pull c ⁻¹' cell ws) (hk : IsCompact (closure (cell ws))) (i : I) (q : Qty) :
    net (mesh c p) (Flow.flux i q) vs (fun _ => 1) =
      mix c q (fun r => net p (Flow.flux i r) ws (fun _ => 1)) := by
  have hk' : IsCompact (closure (cell vs)) := by rw [hs]; exact probe_compact c hk
  simp only [exact_flux (smooth_mesh c hc i q) hk',unit_cell c hs,
    flux_account c hp hc i q (unit_nice ws) (unit_compact hk),
    exact_flux (hc i _) hk]

variable [Fintype I] {J : Flow.Loads I}

theorem mixed_cell_estimate (hp : Spatial p) (h : Flow.RegularData p J)
    (hs : cell vs = pull c ⁻¹' cell ws) (hk : IsCompact (closure (cell ws))) (i : I) (q : Qty) :
    |mix c q (fun r => account (Flow.source i r) (Flow.rhs J i r) p (unit ws) -
      net p (Flow.flux i r) ws (fun _ => 1))| ≤
        Flow.bound (mesh c p) (loads c J) i q (unit vs) := by
  have hk' : IsCompact (closure (cell vs)) := by rw [hs]; exact probe_compact c hk
  have hg := regular_data c hp h
  have he := controls_net hk' (hg.fluxes i q) (hg.bulk i q) (hg.faces i q)
  rw [net_mix c hp h.fluxes hs hk,unit_cell c hs,
    source_account c hp h i q (unit_nice ws) (unit_compact hk)] at he
  rw [mix_sub,unit_cell c hs]
  exact he

theorem mixed_slab_estimate (hp : Spatial p) (h : Flow.RegularData p J)
    (hs : SpatialWalls ws) {a b : ℝ} (hk : IsCompact (closure (cell (slab a b ws))))
    (i : I) (q : Qty) :
    let B := Flow.bound (mesh c p) (loads c J) i q (unit (slab a b (walls c ws)))
    |mix c q (fun r => account (Flow.source i r) (Flow.rhs J i r) p (unit (slab a b ws)) -
      net p (Flow.flux i r) (slab a b ws) (fun _ => 1))| ≤ B ∧
    IsLUB {r | ∃ ψ, InteriorProbe (slab a b ws) ψ ∧
      r = |mix c q (fun k => Flow.residual p J i k ψ)|} B :=
  ⟨mixed_cell_estimate c hp h (slab_walls c hs a b) hk i q,bound_slab c hp h hs hk i q⟩

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.flux_account
#print axioms Kasumi.Impact.Atlas.Boost.unit_cell
#print axioms Kasumi.Impact.Atlas.Boost.net_mix
#print axioms Kasumi.Impact.Atlas.Boost.mixed_cell_estimate
#print axioms Kasumi.Impact.Atlas.Boost.mixed_slab_estimate
