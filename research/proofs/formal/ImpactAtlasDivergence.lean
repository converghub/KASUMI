import ImpactAtlasPatch

/-! Global weak divergence from ordinary leaf divergences and actual jumps.
Every contribution is computed from the same two neighbouring regions. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

structure Edge (α : Type) where
  g : Graph
  l : α
  r : α
  y : Vec

variable {α : Type}

def point (e : Edge α) := face e.g e.y
def meet (g : Graph) (l r : Patch α) (y : Vec) : Edge α :=
  ⟨g,near g (-1) l y,near g 1 r y,y⟩

def readout (p : Patch α) (C : α → Current) : Current :=
  fun k x => C (select p x) k x
def bulk (p : Patch α) (V : α → Scalar) : Scalar :=
  fun x => V (select p x) x
def density (C : α → Current) (a : α) := divergence (C a)
def normal (C : α → Current) (g : Graph) (a : α) := Wedge.work (level g) (C a)
def actual (C : α → Current) (g : Graph) (s : ℝ) (p : Patch α) (y : Vec) :=
  normal C g (near g s p y) (face g y)
def jump (C : α → Current) (e : Edge α) :=
  normal C e.g e.r (point e) - normal C e.g e.l (point e)

def account (V : α → Scalar) (F : Edge α → ℝ) : Patch α → Source
  | .leaf a => volumeTerm (V a)
  | .split g l r => splice g (account V F l) (account V F r) (F ∘ meet g l r)

def Smooth (p : Patch α) (C : α → Current) := Every (fun a => ∀ k, ContDiff ℝ 1 (C a k)) p
def RegularFaces (F : Edge α → ℝ) : Patch α → Prop
  | .leaf _ => True
  | .split g l r => RegularFaces F l ∧ RegularFaces F r ∧ Nice (F ∘ meet g l r)

variable {C : α → Current} {p : Patch α}

theorem readout_split (g : Graph) (l r : Patch α) (C : α → Current) :
    readout (.split g l r) C = branch g (readout l C) (readout r C) := by
  funext k x
  simp only [readout,select,branch]
  split <;> rfl

theorem smooth_normal (h : Smooth p C) (g : Graph) :
    Every (fun a => Continuous (normal C g a)) p :=
  every_mono h fun _ ha => continuous_finset_sum Finset.univ fun k _ =>
    (ha k).continuous.mul (normal_cont g k)

theorem trace_nice (h : Smooth p C) (g : Graph) (s : ℝ) :
    Nice (actual C g s p) :=
  near_nice g s (f := fun a y => normal C g a (face g y))
    (every_mono (smooth_normal h g) fun _ ha => nice (ha.comp (face_cont g)))

theorem trace_actual (h : Smooth p C) (g : Graph) (s : ℝ) (hs : Sign s) :
    Trace g s (Wedge.work (level g) (readout p C)) (actual C g s p) := by
  have H := adjacent g s hs (p := p) (f := normal C g) (smooth_normal h g)
  exact H

theorem jump_nice (h : Smooth p C) : RegularFaces (jump C) p := by
  induction p with
  | leaf a => trivial
  | split g l r hl hr =>
    rw [Smooth,Every] at h
    exact ⟨hl h.1,hr h.2,nice_sub (trace_nice h.2 g 1) (trace_nice h.1 g (-1))⟩

theorem global_weak (h : Smooth p C) :
    Weak (readout p C) (account (density C) (jump C) p) := by
  induction p with
  | leaf a => exact classical_current h
  | split g l r hl hr =>
    rw [Smooth,Every] at h
    rw [readout_split,account]
    exact glue g (hl h.1) (hr h.2) (trace_nice h.1 g (-1)) (trace_nice h.2 g 1)
      (trace_actual h.1 g (-1) (.inr rfl)) (trace_actual h.2 g 1 (.inl rfl))

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.readout_split
#print axioms Kasumi.Impact.Atlas.smooth_normal
#print axioms Kasumi.Impact.Atlas.trace_nice
#print axioms Kasumi.Impact.Atlas.trace_actual
#print axioms Kasumi.Impact.Atlas.jump_nice
#print axioms Kasumi.Impact.Atlas.global_weak
