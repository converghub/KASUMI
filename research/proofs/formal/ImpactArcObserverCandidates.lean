import ImpactArcObserverData

/-! Explicit finite arithmetic for both endpoints, including a directly measured hidden state. A zero-slope channel contributes no bound on a nonempty record. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (r : Rig) (R : ι → Sample) (C : κ → Channel) (ε : ℝ)
open scoped Classical

def atHidden := (Finset.univ.filter fun i => (R i).x = hidden r).image
  (fun i => price r (R i).u)

def channelLow (d : Channel) (ε : ℝ) :=
  (d.observed - d.offset) / d.slope - ε / |d.slope|
def channelHigh (d : Channel) (ε : ℝ) :=
  (d.observed - d.offset) / d.slope + ε / |d.slope|

def live := Finset.univ.filter fun j => (C j).slope ≠ 0

def leftEdges := insert 0
  (((ceilings (hidden r) R).image (price r)) ∪ (live C).image fun j => channelLow (C j) ε)
def rightEdges := insert (cap r)
  ((Finset.univ.image fun i => price r (support (R i) (hidden r))) ∪
    (live C).image fun j => channelHigh (C j) ε)

def lowerEdge := (leftEdges r R C ε).max' (by exact Finset.insert_nonempty _ _)
def upperEdge := (rightEdges r R C ε).min' (by exact Finset.insert_nonempty _ _)

def limits :=
  if h : (atHidden r R).Nonempty then
    let q := (atHidden r R).max' h
    (q,q)
  else (lowerEdge r R C ε,upperEdge r R C ε)

theorem unseen (hh : ¬ (atHidden r R).Nonempty) : ∀ i, (R i).x ≠ hidden r := by
  intro i hi
  exact hh ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)⟩

omit [Fintype κ] in
theorem fixed_rate (hh : (atHidden r R).Nonempty) {q : ℝ}
    (hq : q ∈ tested r R C ε) : (atHidden r R).max' hh = q := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp ((atHidden r R).max'_mem hh)
  have hx := (Finset.mem_filter.mp hi).2
  rw [←he,hq.1.1 ⟨i,hx⟩ i hx,inverse_price]

theorem enclose_numeric (hh : ¬ (atHidden r R).Nonempty)
    (hb : tested r R C ε ⊆ Ioo 0 (cap r)) :
    tested r R C ε ⊆ Icc (lowerEdge r R C ε) (upperEdge r R C ε) := by
  intro q hq
  obtain ⟨hl,hu⟩ := hq.1.2 (unseen r R hh)
  have hd (j) (hj : j ∈ live C) :
      q ∈ Icc (channelLow (C j) ε) (channelHigh (C j) ε) :=
    (rescale (Finset.mem_filter.mp hj).2 _ _).mp (hq.2 j)
  rw [mem_Icc,lowerEdge,upperEdge,Finset.max'_le_iff,Finset.le_min'_iff]
  constructor
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact (hb hq).1.le
    rcases Finset.mem_union.mp ht with h|h
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact (reverse_price r (hu z hz)).le.trans (inverse_price r q).le
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (hd j hj).1
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl|ht
  · exact (hb hq).2.le
  rcases Finset.mem_union.mp ht with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (inverse_price r q).ge.trans (reverse_price r (hl i)).le
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  exact (hd j hj).2

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.unseen
#print axioms Kasumi.Impact.Atlas.ArcObserver.fixed_rate
#print axioms Kasumi.Impact.Atlas.ArcObserver.enclose_numeric
