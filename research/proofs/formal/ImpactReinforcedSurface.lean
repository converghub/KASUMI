import ImpactReinforcedFrame
import ImpactSurfaceConverse

/-! The transfer includes arbitrary finite families of surface currents.
Equality of their label readings on the original branches suffices for
local attachment, without imposing jump cancellation as an extra input. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

variable {I β : Type} {S : Material} {p : Flow.Mesh I} {A : Set X}
  {W : β → Surface.Layer (Flow.State I)} {J J' : Flow.Loads I}

def KeepsTags (S : Material) (W : β → Surface.Layer (Flow.State I)) :=
  ∀ b m, Fits S m → (W b).tag (state S m) = (W b).tag m

theorem edges_iff {P Q : Flow.Face I → Prop} (hp : Every (Fits S) p)
    (h : ∀ e, Fits S e.l → Fits S e.r → (Q (edge S e) ↔ P e)) :
    OnEdges Q (mesh S p) A ↔ OnEdges P p A := by
  refine ⟨fun hq => ?_,fun h₀ => edges_mesh hp h₀ (fun e hl hr => (h e hl hr).mpr)⟩
  induction p generalizing A with
  | leaf => trivial
  | split g l r hl hr =>
    rw [Every] at hp
    rw [mesh,OnEdges] at hq
    refine ⟨hl hp.1 hq.1,hr hp.2 hq.2.1,?_⟩
    filter_upwards [hq.2.2] with y hy ha
    specialize hy ha
    rw [meet_mesh] at hy
    exact (h _ (every_near hp.1 _ _ _) (every_near hp.2 _ _ _)).mp hy

theorem presents_iff (hp : Every (Fits S) p) (hw : KeepsTags S W) :
    Surface.presents (mesh S p) W A ↔ Surface.presents p W A := by
  have eq (b : β) (x : X) : (W b).tag (select (mesh S p) x) = (W b).tag (select p x) := by
    rw [select_mesh,hw _ _ (every_select hp x)]
  simp only [Surface.presents,Surface.Represents,eq]

theorem packet_eq (hw : KeepsTags S W) (b : β) (f : Surface.Function3)
    (e : Flow.Face I) (hl : Fits S e.l) (hr : Fits S e.r) :
    Surface.packet (W b) f (edge S e) = Surface.packet (W b) f e := by
  simp only [Surface.packet,Surface.encoded,Surface.stamp,edge,hw b _ hl,hw b _ hr]
  rfl

variable [Fintype I] [Fintype β]

theorem attachment_iff (hp : Every (Fits S) p) (hj : Preserves S J J') (hw : KeepsTags S W) :
    OnEdges (Surface.Attached J' W) (mesh S p) A ↔ OnEdges (Surface.Attached J W) p A := by
  refine edges_iff hp (fun e hl hr => ?_)
  have he (b : β) (f : Surface.Function3) := packet_eq hw b f e hl hr
  simp only [Surface.Attached,Flow.combined,rhs_eq hj,he]

theorem conserves_iff (hp : Every (Fits S) p) :
    Surface.Conserves (mesh S p) W A ↔ Surface.Conserves p W A := by
  simp only [Surface.Conserves,summed hp]

theorem boost_conserves_iff (v : Vec) (hp : Every (Fits S) p) :
    Surface.Conserves (Boost.mesh v (mesh S p)) W A ↔ Surface.Conserves (Boost.mesh v p) W A := by
  rw [←boost_mesh]
  exact conserves_iff (boost_fits v hp)

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.edges_iff
#print axioms Kasumi.Impact.Atlas.Reinforced.presents_iff
#print axioms Kasumi.Impact.Atlas.Reinforced.packet_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.attachment_iff
#print axioms Kasumi.Impact.Atlas.Reinforced.conserves_iff
#print axioms Kasumi.Impact.Atlas.Reinforced.boost_conserves_iff
