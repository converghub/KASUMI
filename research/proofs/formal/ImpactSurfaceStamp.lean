import ImpactSurfaceLift

/-! Transport a chart density onto any representation by cells. Only the almost-everywhere tag in the volume is needed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable {α : Type} {p : Patch α} {g : Graph} {f : Function3}

def labelled (g : Graph) (f : Function3) (u : α → ℝ) (a : α) := lift g f (u a)

def stamp (g : Graph) (u : α → ℝ) (e : Edge α) :=
  (u e.r - u e.l) * dx g.n (level e.g) (point e)

def encoded (g : Graph) (f : Function3) (u : α → ℝ) (e : Edge α) :=
  stamp g u e * f (project g.n (point e))

variable (u : α → ℝ)

theorem local_stamp : jump (labelled g f u) = encoded g f u := by
  funext e
  simp only [jump,normal,labelled,lift_normal,encoded,stamp,point]
  ring

theorem lifted_normal (g : Graph) (hf : Continuous f) (b : Graph) :
    Every (fun a => Continuous (normal (labelled g f u) b a)) p := by
  induction p with
  | leaf a =>
    exact continuous_finset_sum Finset.univ fun k _ =>
      (lifted (g := g) (u a) hf k).mul (normal_cont b k)
  | split _ _ _ hl hr => exact ⟨hl,hr⟩

theorem trace_regular (hf : Continuous f) (b : Graph) (s : ℝ) :
    Nice (actual (labelled g f u) b s p) :=
  near_nice b s (f := fun a y => normal (labelled g f u) b a (face b y))
    (every_mono (lifted_normal u g hf b) fun _ ha => nice (ha.comp (face_cont b)))

theorem trace_labelled (hf : Continuous f) (b : Graph) (s : ℝ) (hs : Sign s) :
    Trace b s (Wedge.work (level b) (readout p (labelled g f u)))
      (actual (labelled g f u) b s p) :=
  adjacent b s hs (p := p) (f := normal (labelled g f u) b) (lifted_normal u g hf b)

theorem encoded_regular (g : Graph) (hf : Continuous f) (p : Patch α) :
    RegularFaces (encoded g f u) p := by
  rw [←local_stamp]
  induction p with
  | leaf a => trivial
  | split b l r hl hr =>
    exact ⟨hl,hr,nice_sub (trace_regular u hf b 1) (trace_regular u hf b (-1))⟩

theorem encoded_weak (g : Graph) (hf : Continuous f) (p : Patch α) :
    Weak (readout p (labelled g f u)) (surface p (encoded g f u)) := by
  rw [←local_stamp]
  induction p with
  | leaf a => exact lift_weak g hf (u a)
  | split b l r hl hr =>
    rw [readout_split]
    exact glue b hl hr (trace_regular u hf b (-1)) (trace_regular u hf b 1)
      (trace_labelled u hf b (-1) (.inr rfl)) (trace_labelled u hf b 1 (.inl rfl))

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.local_stamp
#print axioms Kasumi.Impact.Atlas.Surface.lifted_normal
#print axioms Kasumi.Impact.Atlas.Surface.trace_regular
#print axioms Kasumi.Impact.Atlas.Surface.trace_labelled
#print axioms Kasumi.Impact.Atlas.Surface.encoded_regular
#print axioms Kasumi.Impact.Atlas.Surface.encoded_weak
