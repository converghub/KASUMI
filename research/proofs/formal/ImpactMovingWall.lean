import ImpactMovingBudget
import ImpactAtlasLedger

/-! Arbitrary finite intersections of moving spatial walls. Their order,
including ownership of coincident faces, is preserved. The exterior
caloric flux is transported wall by wall, before any balance law. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set Control

def SpatialWalls (ws : List Wall) := ∀ w ∈ ws, w.g.n ≠ 0

def wall (c : Vec) (w : Wall) : Wall :=
  ⟨graph c w.g,w.s,w.sign⟩

def walls (c : Vec) (ws : List Wall) := ws.map (wall c)

variable (c : Vec) {ws : List Wall} {w : Wall}

theorem spatial_cons : SpatialWalls (w::ws) ↔ w.g.n ≠ 0 ∧ SpatialWalls ws := by
  simp [SpatialWalls]

theorem spatial_walls (hw : SpatialWalls ws) : SpatialWalls (walls c ws) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact hw a ha

theorem walls_cancel (ws : List Wall) : walls (-c) (walls c ws) = ws := by
  have h : wall (-c) ∘ wall c = id := by
    funext w
    simp only [Function.comp_apply,wall,graph_cancel,id]
  simp only [walls,List.map_map,h,List.map_id]

theorem site_wall (hw : w.g.n ≠ 0) :
    site (wall c w) = pull c ⁻¹' site w :=
  side_graph c hw w.s

theorem cell_walls (hw : SpatialWalls ws) :
    cell (walls c ws) = pull c ⁻¹' cell ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw,hs⟩ := spatial_cons.mp hw
    change site (wall c w) ∩ cell (walls c ws) = pull c ⁻¹' (site w ∩ cell ws)
    rw [site_wall c hw,ih hs,preimage_inter]

theorem interval_pull (a b : ℝ) :
    pull c ⁻¹' {x : X | a < x 0 ∧ x 0 < b} = {x : X | a < x 0 ∧ x 0 < b} := by
  ext x
  simp only [mem_preimage,mem_setOf,pull_time]

theorem slab_walls (hw : SpatialWalls ws) (a b : ℝ) :
    cell (slab a b (walls c ws)) = pull c ⁻¹' cell (slab a b ws) := by
  rw [slab_domain,slab_domain,cell_walls c hw,preimage_inter,interval_pull]

theorem unit_walls (hw : SpatialWalls ws) :
    unit (walls c ws) = unit ws ∘ pull c := by
  rw [unit,cell_walls c hw]
  exact restrict_pull c _ (fun _ => 1)

theorem unit_slab (hw : SpatialWalls ws) (a b : ℝ) :
    unit (slab a b (walls c ws)) = unit (slab a b ws) ∘ pull c := by
  rw [unit,slab_walls c hw]
  exact restrict_pull c _ (fun _ => 1)

theorem visible_walls (hw : w.g.n ≠ 0) (hs : SpatialWalls ws) :
    visible (wall c w) (walls c ws) = chart c w.g.n ⁻¹' visible w ws := by
  induction ws with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb,hs⟩ := spatial_cons.mp hs
    change Control.inclusion (wall c w) (wall c b) ∩ visible (wall c w) (walls c bs) =
      chart c w.g.n ⁻¹' (Control.inclusion w b ∩ visible w bs)
    rw [ih hs,preimage_inter]
    congr 1
    ext y
    simp only [Control.inclusion,wall,mem_setOf,mem_preimage,look_graph c hw hb]

variable {I : Type} {p : Flow.Mesh I} {C D : Flow.State I → Current}

theorem actual_mesh (hp : Spatial p) (h : ∀ m, D (state c m) = carry c (C m))
    {g : Graph} (hg : g.n ≠ 0) (s : ℝ) :
    actual D (graph c g) s (mesh c p) = actual C g s p ∘ chart c g.n := by
  funext y
  simp only [actual,normal,near_mesh c hg s hp,h,level_graph c hg,work_carry,
    face_graph c hg,Function.comp_apply]

theorem outgoing_mesh (hp : Spatial p) (h : ∀ m, D (state c m) = carry c (C m))
    (hw : w.g.n ≠ 0) (hs : SpatialWalls ws) (φ : Scalar) :
    outgoing (wall c w) (walls c ws) (mesh c p) D (φ ∘ pull c) = outgoing w ws p C φ := by
  have he : Control.inside (wall c w) (walls c ws) (mesh c p) D =
      Control.inside w ws p C ∘ chart c w.g.n := by
    rw [Control.inside,visible_walls c hw hs]
    change (chart c w.g.n ⁻¹' visible w ws).indicator (actual D (graph c w.g) w.s (mesh c p)) = _
    rw [actual_mesh c hp h hw]
    exact funext fun _ => indicator_comp_right _
  rw [outgoing,he]
  exact congrArg (fun r => -w.s * r) (area_graph c hw (u := Control.inside w ws p C)
    (v := Control.inside w ws p C ∘ chart c w.g.n) (fun _ => rfl) φ)

theorem net_mesh (hp : Spatial p) (h : ∀ m, D (state c m) = carry c (C m))
    (hs : SpatialWalls ws) (φ : Scalar) :
    net (mesh c p) D (walls c ws) (φ ∘ pull c) = net p C ws φ := by
  induction ws generalizing φ with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw,hs⟩ := spatial_cons.mp hs
    change net (mesh c p) D (wall c w :: walls c ws) (φ ∘ pull c) = _
    simp only [net,outgoing_mesh c hp h hw hs,site_wall c hw,restrict_pull,ih hs]

theorem exterior_mesh (hp : Spatial p) (h : ∀ m, D (state c m) = carry c (C m))
    (hs : SpatialWalls ws) (a b : ℝ) :
    exterior (mesh c p) D (walls c ws) a b = exterior p C ws a b := by
  have ht := net_mesh c hp h hs ({x : X | a < x 0 ∧ x 0 < b}.indicator (fun _ => 1))
  rw [←restrict_pull,interval_pull] at ht
  exact ht

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.spatial_cons
#print axioms Kasumi.Impact.Atlas.Boost.spatial_walls
#print axioms Kasumi.Impact.Atlas.Boost.walls_cancel
#print axioms Kasumi.Impact.Atlas.Boost.site_wall
#print axioms Kasumi.Impact.Atlas.Boost.cell_walls
#print axioms Kasumi.Impact.Atlas.Boost.interval_pull
#print axioms Kasumi.Impact.Atlas.Boost.slab_walls
#print axioms Kasumi.Impact.Atlas.Boost.unit_walls
#print axioms Kasumi.Impact.Atlas.Boost.unit_slab
#print axioms Kasumi.Impact.Atlas.Boost.visible_walls
#print axioms Kasumi.Impact.Atlas.Boost.actual_mesh
#print axioms Kasumi.Impact.Atlas.Boost.outgoing_mesh
#print axioms Kasumi.Impact.Atlas.Boost.net_mesh
#print axioms Kasumi.Impact.Atlas.Boost.exterior_mesh
