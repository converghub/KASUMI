import ImpactMovingSlice
import ImpactMovingDecode
import ImpactResolvedControl

/-! The complete nine-entry thermal ledger in a moving control volume,
including both time slices and the oriented exterior integral. Holding
the discrete histories fixed consequently preserves all eight allocations. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set Control

variable (c : Vec) {I : Type} [Fintype I] {p : Flow.Mesh I} {ws : List Wall}

theorem spatial_box (l r : Vec) (hs : SpatialWalls ws) : SpatialWalls (box l r ws) := by
  simp only [box,spatial_cons,lower,upper,plane]
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,hs⟩

theorem moved_compact {a b : ℝ} (hs : SpatialWalls ws)
    (hk : IsCompact (closure (cell (slab a b ws)))) :
    IsCompact (closure (cell (slab a b (walls c ws)))) := by
  rw [slab_walls c hs]
  exact probe_compact c hk

theorem ledger_mesh (hp : Spatial p) (hs : SpatialWalls ws)
    (J : Flow.Loads I) (a b : ℝ) :
    ledger (mesh c p) (loads c J) (walls c ws) a b = ledger p J ws a b := by
  have hl : (lower 0 a).g = plane 0 a := rfl
  have hu : (upper 0 b).g = plane 0 b := rfl
  simp only [ledger,unit_slab c hs,work_mesh c hp,heats_mesh c hp,
    slice_mesh c hp (current_state c) hl hs,slice_mesh c hp (current_state c) hu hs,
    exterior_mesh c hp (current_state c) hs]

theorem decoded_ledger (hp : Spatial p) (hs : SpatialWalls ws)
    (M : I → Resolved.Model) (a b : ℝ) :
    ledger (mesh c p) (Resolved.decode M) (walls c ws) a b =
      ledger p (Resolved.decode M) ws a b := by
  have hl : (lower 0 a).g = plane 0 a := rfl
  have hu : (upper 0 b).g = plane 0 b := rfl
  simp only [ledger,unit_slab c hs,decoded_work c M hp,decoded_heats c M hp,
    slice_mesh c hp (current_state c) hl hs,slice_mesh c hp (current_state c) hu hs,
    exterior_mesh c hp (current_state c) hs]

theorem slab_budget (hp : Spatial p) (hc : Flow.SmoothFlux p) (hs : SpatialWalls ws)
    (J : Flow.Loads I) (a b : ℝ) :
    Flow.budget (mesh c p) (loads c J) (unit (slab a b (walls c ws))) =
      Flow.budget p J (unit (slab a b ws)) := by
  rw [unit_slab c hs,budget_mesh c hp hc]

theorem sharp_slab (hp : Spatial p) (hc : Flow.SmoothFlux p) (hs : SpatialWalls ws)
    {J : Flow.Loads I} (hm : Flow.MeasurableHeat p J) {a b : ℝ}
    (hk : IsCompact (closure (cell (slab a b ws)))) :
    IsLUB {r | ∃ ψ, InteriorProbe (slab a b (walls c ws)) ψ ∧
      r = |Flow.mismatch (mesh c p) (loads c J) ψ|} (Flow.budget p J (unit (slab a b ws))) := by
  have h := measurable_heat c hp hm
  rw [←slab_budget c hp hc hs]
  have he := max_inside (moved_compact c hs hk) (Flow.smooth_heat (smooth_mesh c hc))
    (Flow.volume_regular h) (Flow.face_regular h)
  refine ⟨?_,fun r hr => he.2 ?_⟩
  · rintro _ ⟨ψ,hψ,rfl⟩
    exact he.1 ⟨ψ,hψ,by rw [Flow.mismatch_eq h hψ.1,abs_neg]⟩
  rintro _ ⟨ψ,hψ,rfl⟩
  exact hr ⟨ψ,hψ,by rw [Flow.mismatch_eq h hψ.1,abs_neg]⟩

theorem moved_slab (hp : Spatial p) (hc : Flow.SmoothFlux p) (hs : SpatialWalls ws)
    {a b : ℝ} (hab : a < b) (hk : IsCompact (closure (cell (slab a b ws))))
    {M : I → Resolved.Model} (h : Resolved.RegularField M p (cell (slab a b ws))) :
    let q := mesh c p
    let S := slab a b (walls c ws)
    let J := Resolved.decode M
    Resolved.IntegrableReadings q J (unit S) ∧ Flow.Distribution q J (cell S) ∧
    (∀ i k, net q (Flow.flux i k) S (fun _ => 1) =
      account (Flow.source i k) (Flow.rhs J i k) q (unit S)) ∧
    Balance.Closed (ledger q J (walls c ws) a b) ∧
    net q current S (fun _ => 1) - Flow.work q J (unit S) = ∑ i, Flow.heats q J (unit S) i ∧
    ∀ i, 0 ≤ Flow.heats q J (unit S) i := by
  have h' := regular_field c hp h
  rw [←slab_walls c hs] at h'
  exact Resolved.slab_balance h' hab (moved_compact c hs hk) (smooth_mesh c hc)

open CompareFV Film
variable {C F P U : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype U]

theorem allocation_mesh (hp : Spatial p) (hs : SpatialWalls ws) (J : Flow.Loads I)
    (a b : ℝ) (S : Scheme C F P U) (q : ℝ → FaceHeat.State C P U)
    (t : ℕ → ℝ) (v z : ℕ → FaceHeat.State C P U) (N : ℕ) :
    Balance.allocation S q t v z N a b (ledger (mesh c p) (loads c J) (walls c ws) a b) =
      Balance.allocation S q t v z N a b (ledger p J ws a b) :=
  congrArg (Balance.allocation S q t v z N a b) (ledger_mesh c hp hs J a b)

theorem decoded_allocation (hp : Spatial p) (hs : SpatialWalls ws) (M : I → Resolved.Model)
    (a b : ℝ) (S : Scheme C F P U) (q : ℝ → FaceHeat.State C P U)
    (t : ℕ → ℝ) (v z : ℕ → FaceHeat.State C P U) (N : ℕ) :
    Balance.allocation S q t v z N a b
      (ledger (mesh c p) (Resolved.decode M) (walls c ws) a b) =
      Balance.allocation S q t v z N a b (ledger p (Resolved.decode M) ws a b) :=
  congrArg (Balance.allocation S q t v z N a b) (decoded_ledger c hp hs M a b)

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.spatial_box
#print axioms Kasumi.Impact.Atlas.Boost.moved_compact
#print axioms Kasumi.Impact.Atlas.Boost.ledger_mesh
#print axioms Kasumi.Impact.Atlas.Boost.decoded_ledger
#print axioms Kasumi.Impact.Atlas.Boost.slab_budget
#print axioms Kasumi.Impact.Atlas.Boost.sharp_slab
#print axioms Kasumi.Impact.Atlas.Boost.moved_slab
#print axioms Kasumi.Impact.Atlas.Boost.allocation_mesh
#print axioms Kasumi.Impact.Atlas.Boost.decoded_allocation
