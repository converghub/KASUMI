import ImpactAtlasSum

/-! The three bulk rates and two surface rates are defined separately. The
aggregate thermal equation follows from the phase equations and contacts. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Flow
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable {I : Type} [Fintype I]

def fluid (m : State I) := loss m false
def solid (m : State I) := loss m true
def volumeHeat (m : State I) (x : X) :=
  compression m x + drag m x + fluid m x + solid m x

def pressure (J : Loads I) (e : Face I) := ∑ i, (J e i).work
def front (J : Loads I) (e : Face I) := ∑ i, (J e i).shock
def sliding (J : Loads I) (e : Face I) := ∑ i, (J e i).slip
def faceHeat (J : Loads I) (e : Face I) := pressure J e + front J e + sliding J e

structure MeasurableHeat (p : Mesh I) (J : Loads I) : Prop where
  compression : Every (fun m => Nice (Coupled.compression m)) p
  drag : Every (fun m => Nice (Coupled.drag m)) p
  fluid : Every (fun m => Nice (fluid m)) p
  solid : Every (fun m => Nice (solid m)) p
  pressure : RegularFaces (pressure J) p
  front : RegularFaces (front J) p
  slip : RegularFaces (sliding J) p

variable {p : Mesh I} {J : Loads I} {A : Set X}

theorem every_add {α : Type} {t : Patch α} {f g : α → Scalar}
    (hf : Every (fun a => Nice (f a)) t) (hg : Every (fun a => Nice (g a)) t) :
    Every (fun a => Nice (fun x => f a x + g a x)) t := by
  induction t with
  | leaf a => exact Nice.add (show Nice (f a) from hf) hg
  | split g l r hl hr =>
    rw [Every] at hf hg ⊢
    exact ⟨hl hf.1 hg.1,hr hf.2 hg.2⟩

theorem volume_regular (h : MeasurableHeat p J) :
    Every (fun m => Nice (volumeHeat m)) p := by
  have he := every_add h.compression h.drag
  have hf := every_add (f := fun m x => compression m x + drag m x) he h.fluid
  exact every_add (f := fun m x => compression m x + drag m x + fluid m x) hf h.solid

theorem face_regular (h : MeasurableHeat p J) : RegularFaces (faceHeat J) p :=
  regular_add (regular_add h.pressure h.front) h.slip

theorem joint_heat {e : Face I} (h : Contacts J e) :
    jump current e = faceHeat J e ∧ 0 ≤ front J e ∧ 0 ≤ sliding J e := by
  refine ⟨?_,Finset.sum_nonneg fun i _ => (joint_transfer (h.2 i).1).2.1,
    Finset.sum_nonneg fun i _ => (joint_transfer (h.2 i).1).2.2⟩
  change jump (summed .caloric) e = _
  rw [combined_jump _ h]
  simp only [combined,rhs,rightHand,faceHeat,pressure,front,sliding,Finset.sum_add_distrib]

theorem data_heat (h : CoupledLaw p J A) :
    EqualData (density current) volumeHeat (jump current) (faceHeat J) p A :=
  ⟨h.1.mono (fun _ hx ha => (mixture_rate (hx ha).1).1),
    edges_mono h.2 (fun _ he => (joint_heat he).1)⟩

theorem smooth_heat (hc : SmoothFlux p) : Smooth p current :=
  summed_smooth hc .caloric

theorem heat_balance (hc : SmoothFlux p) (h : CoupledLaw p J A)
    {φ : Scalar} (hp : Test φ) (hs : Function.support φ ⊆ A) :
    (∫ x, Wedge.work φ (readout p current) x) + account volumeHeat (faceHeat J) p φ = 0 :=
  assemble (smooth_heat hc) (data_heat h) hp hs

end Kasumi.Impact.Atlas.Flow
#print axioms Kasumi.Impact.Atlas.Flow.every_add
#print axioms Kasumi.Impact.Atlas.Flow.volume_regular
#print axioms Kasumi.Impact.Atlas.Flow.face_regular
#print axioms Kasumi.Impact.Atlas.Flow.joint_heat
#print axioms Kasumi.Impact.Atlas.Flow.data_heat
#print axioms Kasumi.Impact.Atlas.Flow.smooth_heat
#print axioms Kasumi.Impact.Atlas.Flow.heat_balance
