import ImpactReinforcedJoint
import ImpactAtlasConservation

/-! A substitution theorem for any finite arrangement of interface
graphs. The deformation histories of the leaf states determine the
agreement set. Every active jump is taken on its original graph. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

variable {I : Type}

def mesh (S : Material) : Flow.Mesh I → Flow.Mesh I
  | .leaf m => .leaf (state S m)
  | .split g l r => .split g (mesh S l) (mesh S r)

variable (S : Material) (p : Flow.Mesh I)

theorem select_mesh (x : X) : select (mesh S p) x = state S (select p x) := by
  induction p with
  | leaf => rfl
  | split g l r hl hr =>
    simp only [mesh,select,hl,hr]
    split <;> rfl

theorem near_mesh (g : Graph) (s : ℝ) (y : Vec) :
    near g s (mesh S p) y = state S (near g s p y) := by
  induction p with
  | leaf => rfl
  | split q l r hl hr =>
    simp only [mesh,near,hl,hr]
    split <;> rfl

theorem meet_mesh (g : Graph) (l r : Flow.Mesh I) (y : Vec) :
    meet g (mesh S l) (mesh S r) y = edge S (meet g l r y) := by
  simp only [meet,edge,near_mesh]

variable {S p} {J J' : Flow.Loads I} {A : Set X}

theorem every_near {P : Flow.State I → Prop} (hp : Every P p) (g : Graph) (s : ℝ) (y : Vec) :
    P (near g s p y) := by
  induction p with
  | leaf a => exact hp
  | split q l r hl hr =>
    rw [Every] at hp
    rw [near]
    split
    · exact hl hp.1
    exact hr hp.2

theorem every_mesh {P Q : Flow.State I → Prop} (hp : Every (Fits S) p) (h : Every P p)
    (f : ∀ m, Fits S m → P m → Q (state S m)) : Every Q (mesh S p) := by
  induction p with
  | leaf a => exact f a hp h
  | split g l r hl hr =>
    rw [Every] at hp h
    exact ⟨hl hp.1 h.1,hr hp.2 h.2⟩

theorem edges_mesh {P Q : Flow.Face I → Prop} (hp : Every (Fits S) p) (h : OnEdges P p A)
    (f : ∀ e, Fits S e.l → Fits S e.r → P e → Q (edge S e)) :
    OnEdges Q (mesh S p) A := by
  induction p generalizing A with
  | leaf => trivial
  | split g l r hl hr =>
    rw [Every] at hp
    rw [OnEdges] at h
    refine ⟨hl hp.1 h.1,hr hp.2 h.2.1,?_⟩
    filter_upwards [h.2.2] with y hy ha
    rw [meet_mesh]
    exact f _ (every_near hp.1 _ _ _) (every_near hp.2 _ _ _) (hy ha)

theorem smooth_mesh (hp : Every (Fits S) p) (h : Flow.SmoothFlux p) :
    Flow.SmoothFlux (mesh S p) := by
  intro i q
  refine every_mesh hp (h i q) ?_
  intro m hm hm'
  rw [flux_eq hm]
  exact hm'

theorem coupled [Fintype I] (hp : Every (Fits S) p) (hj : Preserves S J J')
    (h : Flow.CoupledLaw p J A) : Flow.CoupledLaw (mesh S p) J' A := by
  refine ⟨?_,edges_mesh hp h.2 (fun _ => contacts hj)⟩
  filter_upwards [h.1] with x hx ha
  rw [select_mesh]
  exact interior (every_select hp x) (hx ha)

theorem readout_eq {C C' : Flow.State I → Current} (hp : Every (Fits S) p)
    (hc : ∀ m, Fits S m → C' (state S m) = C m) :
    readout (mesh S p) C' = readout p C := by
  funext k x
  rw [readout,select_mesh,hc _ (every_select hp x)]
  rfl

theorem account_eq {V V' : Flow.State I → Scalar} {F F' : Flow.Face I → ℝ}
    (hp : Every (Fits S) p) (hv : ∀ m, Fits S m → V' (state S m) = V m)
    (hf : ∀ e, Fits S e.l → Fits S e.r → F' (edge S e) = F e) :
    account V' F' (mesh S p) = account V F p := by
  induction p with
  | leaf a => rw [mesh,account,account,hv _ hp]
  | split g l r hl hr =>
    rw [Every] at hp
    have he : F' ∘ meet g (mesh S l) (mesh S r) = F ∘ meet g l r := by
      funext y
      rw [Function.comp_apply,meet_mesh,hf _ (every_near hp.1 _ _ _) (every_near hp.2 _ _ _)]
      rfl
    rw [mesh,account,account,hl hp.1,hr hp.2,he]

theorem faces_mesh {F F' : Flow.Face I → ℝ} (h : RegularFaces F p)
    (hf : ∀ e, F' (edge S e) = F e) :
    RegularFaces F' (mesh S p) := by
  induction p with
  | leaf => trivial
  | split g l r hl hr =>
    rw [RegularFaces] at h
    have he : F' ∘ meet g (mesh S l) (mesh S r) = F ∘ meet g l r := by
      funext y
      rw [Function.comp_apply,meet_mesh,hf]
      rfl
    refine ⟨hl h.1,hr h.2.1,?_⟩
    rw [he]
    exact h.2.2

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.select_mesh
#print axioms Kasumi.Impact.Atlas.Reinforced.near_mesh
#print axioms Kasumi.Impact.Atlas.Reinforced.meet_mesh
#print axioms Kasumi.Impact.Atlas.Reinforced.every_near
#print axioms Kasumi.Impact.Atlas.Reinforced.every_mesh
#print axioms Kasumi.Impact.Atlas.Reinforced.edges_mesh
#print axioms Kasumi.Impact.Atlas.Reinforced.smooth_mesh
#print axioms Kasumi.Impact.Atlas.Reinforced.coupled
#print axioms Kasumi.Impact.Atlas.Reinforced.readout_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.account_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.faces_mesh
