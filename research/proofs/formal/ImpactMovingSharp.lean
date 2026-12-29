import ImpactMovingResidual
import ImpactMovingControl

/-! The optimal phase bound in a new frame is the supremum of one
linear combination of residuals with one common test. This retains
cancellations between rows, including on sharp control volumes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set Control
open Flow (Qty)

variable (c : Vec) {φ ψ : Scalar} {ws : List Wall}

theorem probe (h : Probe φ ψ) : Probe (φ ∘ pull c) (ψ ∘ pull c) :=
  ⟨probe_test c h.1,fun x => h.2 (pull c x)⟩

theorem probe_back (h : Probe (φ ∘ pull c) ψ) : Probe φ (ψ ∘ pull (-c)) := by
  refine ⟨probe_test (-c) h.1,fun x => ?_⟩
  simpa only [Function.comp_apply,pull_neg] using h.2 (pull (-c) x)

theorem interior_probe {vs : List Wall} (hs : cell vs = pull c ⁻¹' cell ws)
    (h : InteriorProbe ws ψ) : InteriorProbe vs (ψ ∘ pull c) := by
  refine ⟨probe_test c h.1,?_,fun x => h.2.2 (pull c x)⟩
  rw [probe_tsupport,hs]
  exact preimage_mono h.2.1

variable {I : Type} [Fintype I] {p : Flow.Mesh I} {J : Flow.Loads I}

theorem bound_sharp (hp : Spatial p) (h : Flow.RegularData p J)
    (ht : Test φ) (hn : 0 ≤ φ) (i : I) (q : Qty) :
    IsLUB {r | ∃ ψ, Probe φ ψ ∧ r = |mix c q (fun k => Flow.residual p J i k ψ)|}
      (Flow.bound (mesh c p) (loads c J) i q (φ ∘ pull c)) := by
  have he := Flow.bound_sharp (regular_data c hp h) (probe_test c ht)
    (fun x => hn (pull c x)) i q
  refine ⟨?_,fun r hr => he.2 ?_⟩
  · rintro _ ⟨ψ,hψ,rfl⟩
    exact he.1 ⟨_,probe c hψ,by rw [residual_mesh c hp h i q hψ.1]⟩
  rintro _ ⟨ψ,hψ,rfl⟩
  have hb := probe_back c hψ
  exact hr ⟨_,hb,by rw [←residual_mesh c hp h i q hb.1,probe_cancel]⟩

theorem bound_cell (hp : Spatial p) (h : Flow.RegularData p J)
    {vs : List Wall} (hs : cell vs = pull c ⁻¹' cell ws)
    (hk : IsCompact (closure (cell ws))) (i : I) (q : Qty) :
    IsLUB {r | ∃ ψ, InteriorProbe ws ψ ∧ r = |mix c q (fun k => Flow.residual p J i k ψ)|}
      (Flow.bound (mesh c p) (loads c J) i q (unit vs)) := by
  have hk' : IsCompact (closure (cell vs)) := by rw [hs]; exact probe_compact c hk
  have hs' : cell ws = pull (-c) ⁻¹' cell vs := by rw [hs,preimage_cancel]
  have hg := regular_data c hp h
  have he := max_inside hk' (hg.fluxes i q) (hg.bulk i q) (hg.faces i q)
  refine ⟨?_,fun r hr => he.2 ?_⟩
  · rintro _ ⟨ψ,hψ,rfl⟩
    exact he.1 ⟨_,interior_probe c hs hψ,congrArg abs (residual_mesh c hp h i q hψ.1).symm⟩
  rintro _ ⟨ψ,hψ,rfl⟩
  have hb := interior_probe (-c) hs' hψ
  refine hr ⟨_,hb,?_⟩
  rw [←residual_mesh c hp h i q hb.1,probe_cancel]
  rfl

theorem bound_slab (hp : Spatial p) (h : Flow.RegularData p J) (hs : SpatialWalls ws)
    {a b : ℝ} (hk : IsCompact (closure (cell (slab a b ws)))) (i : I) (q : Qty) :
    IsLUB {r | ∃ ψ, InteriorProbe (slab a b ws) ψ ∧
      r = |mix c q (fun k => Flow.residual p J i k ψ)|}
      (Flow.bound (mesh c p) (loads c J) i q (unit (slab a b (walls c ws)))) :=
  bound_cell c hp h (slab_walls c hs a b) hk i q

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.probe
#print axioms Kasumi.Impact.Atlas.Boost.probe_back
#print axioms Kasumi.Impact.Atlas.Boost.interior_probe
#print axioms Kasumi.Impact.Atlas.Boost.bound_sharp
#print axioms Kasumi.Impact.Atlas.Boost.bound_cell
#print axioms Kasumi.Impact.Atlas.Boost.bound_slab
