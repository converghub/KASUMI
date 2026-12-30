import ImpactReinforcedBody

/-! All five interface constructors, including heat partition by an
arbitrary caloric potential and the instantaneous time-slice law. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

variable {S : Material} {l r b : Body} {x : X} {ν : Vec} {D : ℝ}
  {u : Interface.Caloric} {s t : ℝ} {g : Graph}

theorem force_eq (h : Agreement S b) : Interface.force (body S b) = Interface.force b := by
  unfold Interface.force
  rw [stress_eq h]

theorem seam_eq (h : Agreement S b) : Seam.state (body S b) = Seam.state b := by
  funext z
  delta Seam.state
  rw [(values h z).1,stress_eq h]
  rfl

theorem solid_state (S : Material) (h : Interface.SolidState b x ν u s) :
    Interface.SolidState (body S b) x ν u s :=
  ⟨h.solid,h.density,h.orientation,h.temperature,h.energy,h.thermal,h.pressure,h.adiabatic,
    h.inviscid⟩

theorem work_eq (l r : Body) (hb : Agreement S b) (x : X) :
    Interface.work (body S l) (body S r) (body S b) x = Interface.work l r b x := by
  rw [Interface.work,(values hb x).2]
  rfl

theorem solid_front (hl : Agreement S l) (hr : Agreement S r)
    (h : Interface.SolidFront l r x ν D u s t) :
    Interface.SolidFront (body S l) (body S r) x ν D u s t := by
  refine ⟨solid_state S h.left,solid_state S h.right,potential S h.potential,?_,?_,
    h.massReference,h.direction,h.crossing,h.mass,h.hadamard,?_,?_,h.entropy⟩
  · simp only [body,h.left.solid,h.right.solid,if_true]
  · simp only [body,h.left.solid,h.right.solid,if_true]
  · rw [(values hr x).2,(values hl x).2]
    exact h.impulse
  rw [(values hr x).1,(values hl x).1,work_eq l r hl,work_eq l r hr]
  exact h.hugoniot

theorem slide {B : Interface.Boundary} (hl : Agreement S l) (hr : Agreement S r)
    (h : Interface.Slide B l r x ν D) : Interface.Slide B (body S l) (body S r) x ν D := by
  refine ⟨h.densityL,h.densityR,h.warmL,h.warmR,h.left,h.right,?_,?_,h.heatL,h.heatR⟩
  · rw [force_eq hl]
    exact h.tangent
  rw [force_eq hl,force_eq hr]
  exact h.pressure

theorem law {c j e : ℝ} {f : Vec} (hl : Agreement S l) (hr : Agreement S r)
    (h : Interface.Law l r x ν D c s j f e) :
    Interface.Law (body S l) (body S r) x ν D c s j f e := by
  cases h with
  | pass a b =>
    refine Interface.Law.pass ?_ (by exact b)
    rw [seam_eq hl,seam_eq hr,a]
  | front a b h =>
    rw [fluid_unchanged S a.fluid,fluid_unchanged S b.fluid]
    exact .front a b h
  | surface a b n v h =>
    exact .surface ((congrFun (seam_eq hl) x).trans a) ((congrFun (seam_eq hr) x).trans b) n v h
  | solid h => exact .solid (solid_front hl hr h)
  | slide h => exact .slide (slide hl hr h)

theorem joint {q : Flow.Rates} (hl : Agreement S l) (hr : Agreement S r)
    (h : Flow.Joint g x l r q) : Flow.Joint g x (body S l) (body S r) q := by
  cases h with
  | time h =>
    refine .time ⟨h.clock,h.density,h.velocity,h.caloric,?_⟩
    rw [(values hr x).1,(values hl x).1,h.stored]
  | moving fr h => exact .moving fr (law hl hr h)

variable {I : Type}

def edge (S : Material) (e : Flow.Face I) : Flow.Face I :=
  ⟨e.g,state S e.l,state S e.r,e.y⟩

def Preserves (S : Material) (J J' : Flow.Loads I) := ∀ e, J' (edge S e) = J e

variable {J J' : Flow.Loads I} {e : Flow.Face I}

theorem contacts (hj : Preserves S J J') (hl : Fits S e.l) (hr : Fits S e.r)
    (h : Flow.Contacts J e) : Flow.Contacts J' (edge S e) := by
  refine ⟨h.1,fun i => ⟨?_,(h.2 i).2⟩⟩
  rw [hj]
  exact joint (hl i) (hr i) (h.2 i).1

theorem rhs_eq (hj : Preserves S J J') (i : I) (q : Flow.Qty) (e : Flow.Face I) :
    Flow.rhs J' i q (edge S e) = Flow.rhs J i q e := by
  delta Flow.rhs
  rw [hj]
  cases q <;> rfl

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.force_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.seam_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.solid_state
#print axioms Kasumi.Impact.Atlas.Reinforced.work_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.solid_front
#print axioms Kasumi.Impact.Atlas.Reinforced.slide
#print axioms Kasumi.Impact.Atlas.Reinforced.law
#print axioms Kasumi.Impact.Atlas.Reinforced.joint
#print axioms Kasumi.Impact.Atlas.Reinforced.contacts
#print axioms Kasumi.Impact.Atlas.Reinforced.rhs_eq
