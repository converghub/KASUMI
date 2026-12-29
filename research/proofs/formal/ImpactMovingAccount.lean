import ImpactMovingMesh

/-! A common change of variables applies separately to every leaf and
every visible sheet in the source integral. Products may be signed. The
identities are valid for total integrals without an integrability assumption. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set

variable (c : Vec) {I : Type} {p : Flow.Mesh I}
  {V W : Flow.State I → Scalar} {F G : Flow.Face I → ℝ}

theorem area_graph {g : Graph} (hg : g.n ≠ 0) {u v : Vec → ℝ}
    (h : ∀ y, v y = u (chart c g.n y)) (φ : Scalar) :
    area (graph c g) v (φ ∘ pull c) = area g u φ := by
  simp only [area,Function.comp_apply,h,face_graph c hg]
  exact chart_integral c g.n (fun y => u y * φ (face g y))

theorem face_mesh {g : Graph} {l r : Flow.Mesh I}
    (hg : g.n ≠ 0) (hl : Spatial l) (hr : Spatial r)
    (h : ∀ e, e.g.n ≠ 0 → G (edge c e) = F e) (y : Vec) :
    (G ∘ meet (graph c g) (mesh c l) (mesh c r)) y =
      (F ∘ meet g l r) (chart c g.n y) := by
  rw [Function.comp_apply,meet_mesh c hg hl hr]
  exact h _ hg

theorem regular_faces (hp : Spatial p) (hf : RegularFaces F p)
    (h : ∀ e, e.g.n ≠ 0 → G (edge c e) = F e) :
    RegularFaces G (mesh c p) := by
  induction p with
  | leaf => trivial
  | split g l r hl hr =>
    rw [Spatial] at hp
    rw [RegularFaces] at hf
    rw [mesh,RegularFaces]
    refine ⟨hl hp.2.1 hf.1,hr hp.2.2 hf.2.1,?_⟩
    rw [funext (face_mesh c hp.1 hp.2.1 hp.2.2 h)]
    exact hf.2.2.comp (chart_smooth c g.n).continuous

theorem every_nice (hv : Every (fun m => Nice (V m)) p)
    (h : ∀ x m, W (state c m) x = V m (pull c x)) :
    Every (fun m => Nice (W m)) (mesh c p) := by
  refine every_mesh c hv fun m hm => ?_
  rw [show W (state c m) = V m ∘ pull c from funext fun x => h x m]
  exact hm.comp (pull_smooth c).continuous

theorem component_mesh (hp : Spatial p) (h : ∀ x m, W (state c m) x = V m (pull c x))
    (φ : Scalar) : Flow.component (mesh c p) W (φ ∘ pull c) = Flow.component p V φ := by
  simp only [Flow.component,volumeTerm,bulk,select_mesh c hp,h,Function.comp_apply]
  exact pull_integral c (fun x => bulk p V x * φ x)

theorem account_mesh (hp : Spatial p)
    (hv : Every (fun m => ∀ x, W (state c m) x = V m (pull c x)) p)
    (hf : ∀ e, e.g.n ≠ 0 → G (edge c e) = F e) (φ : Scalar) :
    account W G (mesh c p) (φ ∘ pull c) = account V F p φ := by
  induction p generalizing φ with
  | leaf m =>
    rw [Every] at hv
    simp only [mesh,account,volumeTerm,hv,Function.comp_apply]
    exact pull_integral c (fun x => V m x * φ x)
  | split g l r hl hr =>
    rw [Spatial] at hp
    rw [Every] at hv
    simp only [mesh,account,splice,side_graph c hp.1,restrict_pull,
      hl hp.2.1 hv.1,hr hp.2.2 hv.2]
    rw [area_graph c hp.1 (face_mesh c hp.1 hp.2.1 hp.2.2 hf)]

theorem all_leaves {P : Flow.State I → Prop} (p : Flow.Mesh I) (h : ∀ m, P m) :
    Every P p := by
  induction p with
  | leaf m => exact h m
  | split _ _ _ hl hr => exact ⟨hl,hr⟩

theorem surface_mesh (hp : Spatial p) (hf : ∀ e, e.g.n ≠ 0 → G (edge c e) = F e)
    (φ : Scalar) : surface (mesh c p) G (φ ∘ pull c) = surface p F φ :=
  account_mesh c hp (all_leaves p fun _ _ => rfl) hf φ

theorem work_carry (C : Current) (φ : Scalar) (x : X) :
    Wedge.work (φ ∘ pull c) (carry c C) x = Wedge.work φ C (pull c x) :=
  transport_carry c C φ x

theorem readout_mesh {C D : Flow.State I → Current} (hp : Spatial p)
    (h : ∀ m, D (state c m) = carry c (C m)) :
    readout (mesh c p) D = carry c (readout p C) := by
  funext k x
  rw [readout,select_mesh c hp,h]
  rfl

theorem jump_edge {C D : Flow.State I → Current} (h : ∀ m, D (state c m) = carry c (C m))
    {e : Flow.Face I} (he : e.g.n ≠ 0) :
    jump D (edge c e) = jump C e := by
  change Flow.through (graph c e.g) (point (edge c e)) (D (state c e.r)) -
    Flow.through (graph c e.g) (point (edge c e)) (D (state c e.l)) = _
  simp only [h,Flow.through,level_graph c he,work_carry,edge_point c he]
  rfl

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.area_graph
#print axioms Kasumi.Impact.Atlas.Boost.face_mesh
#print axioms Kasumi.Impact.Atlas.Boost.regular_faces
#print axioms Kasumi.Impact.Atlas.Boost.every_nice
#print axioms Kasumi.Impact.Atlas.Boost.component_mesh
#print axioms Kasumi.Impact.Atlas.Boost.account_mesh
#print axioms Kasumi.Impact.Atlas.Boost.all_leaves
#print axioms Kasumi.Impact.Atlas.Boost.surface_mesh
#print axioms Kasumi.Impact.Atlas.Boost.work_carry
#print axioms Kasumi.Impact.Atlas.Boost.readout_mesh
#print axioms Kasumi.Impact.Atlas.Boost.jump_edge
