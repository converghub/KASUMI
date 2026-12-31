import ImpactMovingGraph

/-! Transport the whole partition, including tie-breaking by directional
derivatives and the actual adjacent states used by each load. No separation
or transversality of distinct sheets is assumed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set

variable {I : Type}

def Spatial : Flow.Mesh I → Prop
  | .leaf _ => True
  | .split g l r => g.n ≠ 0 ∧ Spatial l ∧ Spatial r

def mesh (c : Vec) : Flow.Mesh I → Flow.Mesh I
  | .leaf a => .leaf (state c a)
  | .split g l r => .split (graph c g) (mesh c l) (mesh c r)

def edge (c : Vec) (e : Flow.Face I) : Flow.Face I :=
  ⟨graph c e.g,state c e.l,state c e.r,chart (-c) e.g.n e.y⟩

variable (c : Vec)

theorem mesh_zero (p : Flow.Mesh I) : mesh 0 p = p := by
  induction p <;> simp only [mesh,state_zero,graph_zero, *]

theorem mesh_add (d : Vec) (p : Flow.Mesh I) : mesh d (mesh c p) = mesh (c+d) p := by
  induction p <;> simp only [mesh,state_add,graph_add, *]

theorem mesh_cancel (p : Flow.Mesh I) : mesh (-c) (mesh c p) = p := by
  rw [mesh_add,add_neg_cancel,mesh_zero]

theorem edge_zero (e : Flow.Face I) : edge 0 e = e := by
  simp only [edge,graph_zero,state_zero,neg_zero,chart_zero]

theorem edge_add (d : Vec) (e : Flow.Face I) : edge d (edge c e) = edge (c+d) e := by
  simp only [edge,graph_n,graph_add,state_add,chart_add,neg_add_rev]

theorem edge_cancel (e : Flow.Face I) : edge (-c) (edge c e) = e := by
  rw [edge_add,add_neg_cancel,edge_zero]

theorem edge_point {e : Flow.Face I} (he : e.g.n ≠ 0) :
    pull c (point (edge c e)) = point e := by
  simp only [edge,point,face_graph c he,chart_neg]

variable {p : Flow.Mesh I} {A : Set X}

theorem spatial_mesh (hp : Spatial p) : Spatial (mesh c p) := by
  induction p with
  | leaf => trivial
  | split g l r hl hr =>
    rw [Spatial] at hp
    exact ⟨hp.1,hl hp.2.1,hr hp.2.2⟩

theorem every_mesh {P Q : Flow.State I → Prop} (h : Every P p)
    (f : ∀ m, P m → Q (state c m)) : Every Q (mesh c p) := by
  induction p with
  | leaf a => exact f a h
  | split g l r hl hr =>
    rw [Every] at h
    exact ⟨hl h.1,hr h.2⟩

theorem select_mesh (hp : Spatial p) (x : X) :
    select (mesh c p) x = state c (select p (pull c x)) := by
  induction p with
  | leaf => rfl
  | split g l r hl hr =>
    rw [Spatial] at hp
    simp only [mesh,select,level_graph c hp.1,Function.comp_apply,hl hp.2.1,hr hp.2.2]
    split <;> rfl

theorem near_mesh {g : Graph} (hg : g.n ≠ 0) (s : ℝ) (hp : Spatial p) (y : Vec) :
    near (graph c g) s (mesh c p) y = state c (near g s p (chart c g.n y)) := by
  induction p with
  | leaf => rfl
  | split q l r hl hr =>
    rw [Spatial] at hp
    simp only [mesh,near,look_graph c hg hp.1,hl hp.2.1,hr hp.2.2]
    split <;> rfl

theorem meet_mesh {g : Graph} {l r : Flow.Mesh I} (hg : g.n ≠ 0)
    (hl : Spatial l) (hr : Spatial r) (y : Vec) :
    meet (graph c g) (mesh c l) (mesh c r) y =
      edge c (meet g l r (chart c g.n y)) := by
  simp only [meet,edge,near_mesh c hg _ hl,near_mesh c hg _ hr,chart_cancel]

theorem bulk_mesh {P Q : Flow.State I → X → Prop} (hp : Spatial p)
    (h : OnBulk P p A) (f : ∀ m x, P m (pull c x) → Q (state c m) x) :
    OnBulk Q (mesh c p) (pull c ⁻¹' A) := by
  filter_upwards [(pull_volume c).quasiMeasurePreserving.ae h] with x hx ha
  rw [select_mesh c hp]
  exact f _ x (hx ha)

theorem edges_mesh {P Q : Flow.Face I → Prop} (hp : Spatial p)
    (h : OnEdges P p A) (f : ∀ e, e.g.n ≠ 0 → P e → Q (edge c e)) :
    OnEdges Q (mesh c p) (pull c ⁻¹' A) := by
  induction p generalizing A with
  | leaf => trivial
  | split g l r hl hr =>
    rw [Spatial] at hp
    rw [OnEdges] at h
    rw [mesh,OnEdges,side_graph c hp.1,side_graph c hp.1]
    refine ⟨hl hp.2.1 h.1,hr hp.2.2 h.2.1,?_⟩
    filter_upwards [(chart_volume c g.n).quasiMeasurePreserving.ae h.2.2] with y hy ha
    rw [meet_mesh c hp.1 hp.2.1 hp.2.2]
    rw [mem_preimage,face_graph c hp.1] at ha
    exact f _ hp.1 (hy ha)

theorem smooth_mesh (h : Flow.SmoothFlux p) : Flow.SmoothFlux (mesh c p) := by
  have hs : Every Flow.smooth_all p := Flow.every_all fun i => Flow.every_all fun q => h i q
  exact fun i q => every_mesh c hs fun _ hm k => smooth_all c hm i q k

theorem smooth_mesh_iff : Flow.SmoothFlux (mesh c p) ↔ Flow.SmoothFlux p := by
  refine ⟨fun h => ?_,smooth_mesh c⟩
  simpa only [mesh_cancel] using smooth_mesh (-c) h

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.mesh_zero
#print axioms Kasumi.Impact.Atlas.Boost.mesh_add
#print axioms Kasumi.Impact.Atlas.Boost.mesh_cancel
#print axioms Kasumi.Impact.Atlas.Boost.edge_zero
#print axioms Kasumi.Impact.Atlas.Boost.edge_add
#print axioms Kasumi.Impact.Atlas.Boost.edge_cancel
#print axioms Kasumi.Impact.Atlas.Boost.edge_point
#print axioms Kasumi.Impact.Atlas.Boost.spatial_mesh
#print axioms Kasumi.Impact.Atlas.Boost.every_mesh
#print axioms Kasumi.Impact.Atlas.Boost.select_mesh
#print axioms Kasumi.Impact.Atlas.Boost.near_mesh
#print axioms Kasumi.Impact.Atlas.Boost.meet_mesh
#print axioms Kasumi.Impact.Atlas.Boost.bulk_mesh
#print axioms Kasumi.Impact.Atlas.Boost.edges_mesh
#print axioms Kasumi.Impact.Atlas.Boost.smooth_mesh
#print axioms Kasumi.Impact.Atlas.Boost.smooth_mesh_iff
