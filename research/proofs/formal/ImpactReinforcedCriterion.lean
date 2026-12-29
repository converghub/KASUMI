import ImpactReinforcedAxial
import ImpactReinforcedPrecision

/-! Uniform equivalence for an arbitrary collection of local C²
caloric charts and shock traces. The drive and upstream solid are fixed,
while the jump, side, position, stream and caloric chart may all vary.
This criterion concerns second variations. Compatibility of the new
first-order caloric readings with the flow must be checked separately. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig stretchJ angle)

structure Trace (r : Rig) where
  q : Rig
  family : Family r q
  j : Bool
  i : Bool
  x : X
  inside : x ∈ Rail.domain q.d
  upper : 1 ≤ x 2
  u : Interface.Caloric
  s : ℝ
  smooth : ContDiffAt ℝ 2 (chart u) (q.o.ρ⁻¹*stretchJ q j,s)

variable {r : Rig} {T : Set (Trace r)} {S : Material} {m K w : ℝ}

def ThermalFloor (T : Set (Trace r)) (K : ℝ) :=
  ∀ t ∈ T, SupportsChart t.u t.q.o.ρ⁻¹ (stretchJ t.q t.j) t.s K

def StableOn (S : Material) (T : Set (Trace r)) (m : ℝ) :=
  ∀ t ∈ T, Elliptic (twinBody t.q S t.j t.i) t.x t.q.o.ρ t.u t.s m

theorem chart_obstruction (hm : 0 < m)
    (ha : ∀ t ∈ T, AxialFlat S (stretchJ t.q t.j) (angle t.q.d t.x))
    (he : StableOn S T m) : ThermalFloor T (m/2) :=
  fun t ht => chart_necessary hm (ha t ht) t.smooth (he t ht)

theorem chart_sufficient (hK : 0 < K) (ht : ThermalFloor T K)
    (hw : chartWeight r K ≤ w) (h : Twin r w S) :
    0 < chartMargin r K ∧ StableOn S T (chartMargin r K) := by
  refine ⟨(chart_support r hK).2.1,fun t hx a b c => ?_⟩
  have he : chartWeight t.q K = chartWeight r K := by
    simp only [chartWeight,t.family.1,t.family.2]
  have hm : chartMargin t.q K = chartMargin r K := by
    simp only [chartMargin,t.family.1,t.family.2]
  rw [twin_response (same_family h t.family) t.inside t.upper,←hm]
  exact (chart_support t.q hK).2.2 w (he.trans_le hw) t.j t.i t.x t.inside
    (zero_le_one.trans t.upper) t.u t.s (ht t hx) a b c

theorem chart_criterion (T : Set (Trace r)) :
    (∃ w S m, Twin r w S ∧ 0 < m ∧ StableOn S T m) ↔
      ∃ K > 0, ThermalFloor T K := by
  constructor
  · rintro ⟨w,A,m,h,hm,he⟩
    exact ⟨m/2,half_pos hm,chart_obstruction hm (fun _ _ => twin_flat h _ _) he⟩
  rintro ⟨K,hK,ht⟩
  let w := max (weight r) (chartWeight r K)
  have h := homogeneous r w (le_max_left _ _)
  exact ⟨w,material r w,chartMargin r K,h,chart_sufficient hK ht (le_max_right _ _) h⟩

theorem axial_criterion (T : Set (Trace r)) :
    (∃ S m, 0 < m ∧ StableOn S T m ∧
      ∀ t ∈ T, AxialFlat S (stretchJ t.q t.j) (angle t.q.d t.x)) ↔
      ∃ K > 0, ThermalFloor T K := by
  constructor
  · rintro ⟨A,m,hm,he,ha⟩
    exact ⟨m/2,half_pos hm,chart_obstruction hm ha he⟩
  intro h
  obtain ⟨_,A,m,ha,hm,he⟩ := (chart_criterion T).mpr h
  exact ⟨A,m,hm,he,fun _ _ => twin_flat ha _ _⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.chart_obstruction
#print axioms Kasumi.Impact.Atlas.Reinforced.chart_sufficient
#print axioms Kasumi.Impact.Atlas.Reinforced.chart_criterion
#print axioms Kasumi.Impact.Atlas.Reinforced.axial_criterion
