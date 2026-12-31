import ImpactPopulationDomain

/-! Eight entries plus signed pressure work. The free coordinates are shock and two increments between the actual and implicit histories. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

open Control Film

variable (V : Region E)

abbrev Table := Fin 9 → ℝ

def rest (V : Region E) (i : Fin 4) : ℝ :=
  heats E.p E.J (slabSensor V).φ i.succ

def totalRest := ∑ i, rest V i

def storage := slice E.p current V.walls (upper 0 V.b) -
    slice E.p current V.walls (lower 0 V.a)

def entries (D Q u v : ℝ) : Table :=
  ![Q,rest V 0,rest V 1,rest V 2,rest V 3,D+u,v-u,-v,faceInput V - totalRest V - Q]

def flowTable (G : Plane → ℝ) (x y z : ℝ) : Table :=
  let m := book V G
  ![m.front,m.drag,m.fluid,m.solid,m.slip,x,y,z,m.work]

theorem total_entries (D Q u v : ℝ) :
    ∑ j, entries V D Q u v j = D + faceInput V := by
  simp [entries,totalRest,Fin.sum_univ_succ]
  ring

theorem fixed_channels (hg : observable E G) :
    (book V G).drag = rest V 0 ∧ (book V G).fluid = rest V 1 ∧
    (book V G).solid = rest V 2 ∧ (book V G).slip = rest V 3 := by
  have hh := (balance hg (slabSensor V)).2.2.1
  exact ⟨hh 0,hh 1,hh 2,hh 3⟩

theorem reversible (hg : observable E G) :
    (book V G).work = faceInput V - totalRest V - display (capture V) G := by
  obtain ⟨hd,hf,hs,hl⟩ := fixed_channels V hg
  have he := (closed_book V hg).1
  have hi : (book V G).last - (book V G).first + (book V G).exterior = faceInput V := rfl
  rw [hi,hd,hf,hs,hl,book_front] at he
  rw [totalRest,Fin.sum_univ_four]
  linarith only [he]

theorem restore (hg : observable E G) (D u v : ℝ) :
    flowTable V G (D+u) (v-u) (-v) = entries V D (display (capture V) G) u v := by
  obtain ⟨hd,hf,hs,hl⟩ := fixed_channels V hg
  simp only [flowTable,entries,hd,hf,hs,hl,reversible V hg,book_front]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.total_entries
#print axioms Kasumi.Impact.Atlas.Calorimetry.fixed_channels
#print axioms Kasumi.Impact.Atlas.Calorimetry.reversible
#print axioms Kasumi.Impact.Atlas.Calorimetry.restore
