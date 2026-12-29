import ImpactCylinderRimEnergy

/-! Translate any family of tagged surface currents. The normal coordinate of each
chart may differ from that of the receiving edge. The orientation is preserved. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {I β : Type} (v : Vec) {p : Flow.Mesh I} {J : Flow.Loads I} {A : Set X}
  {W : β → Surface.Layer (Flow.State I)} {e : Flow.Face I}

def transportLayer (B : Surface.Layer (Flow.State I)) : Surface.Layer (Flow.State I) :=
  ⟨advect B.sheet v, transportEnergy v B.energy, B.tag ∘ Boost.state (-v)⟩

theorem transported_presents (hp : Boost.Spatial p) (h : presents p W A) :
    presents (Boost.mesh v p) (transportLayer v ∘ W) (Boost.pull v ⁻¹' A) := by
  intro b
  filter_upwards [(Boost.pull_volume v).quasiMeasurePreserving.ae (h b)] with x hx ha
  simp only [Function.comp_apply,transportLayer,Boost.select_mesh v hp,Boost.state_cancel,
    advect_graph,Boost.level_graph v (g := graph (W b).sheet) (Fin.succ_ne_zero _)]
  exact hx ha

variable (B : Surface.Layer (Flow.State I))

theorem transported_stamp (he : e.g.n ≠ 0) :
    stamp (graph (transportLayer v B).sheet) (transportLayer v B).tag (Boost.edge v e) =
      stamp (graph B.sheet) B.tag e := by
  have h : dx B.sheet.k.succ (level (Boost.graph v e.g)) (point (Boost.edge v e)) =
      dx B.sheet.k.succ (level e.g) (point e) := by
    rw [Boost.level_graph v he,Boost.dx_space,Boost.edge_point v he]
  simp only [stamp,transportLayer,Function.comp_apply,Boost.edge,Boost.state_cancel]
  exact congrArg (_ * ·) h

theorem transported_chart (he : e.g.n ≠ 0) :
    Boost.chart v B.sheet.k.succ (project (graph (transportLayer v B).sheet).n
      (point (Boost.edge v e))) = project (graph B.sheet).n (point e) := by
  change Boost.chart v B.sheet.k.succ (project B.sheet.k.succ (point (Boost.edge v e))) =
    project B.sheet.k.succ (point e)
  rw [Boost.chart_project v (Fin.succ_ne_zero _),Boost.edge_point v he]

theorem transported_packet (he : e.g.n ≠ 0) (f : Function3) :
    packet (transportLayer v B) (f ∘ Boost.chart v B.sheet.k.succ) (Boost.edge v e) =
      packet B f e := by
  rw [packet,encoded,transported_stamp v B he,Function.comp_apply,transported_chart v B he]
  rfl

theorem packet_force (he : e.g.n ≠ 0) (i : Axis) :
    packet (transportLayer v B) (fun y => force (transportLayer v B).energy y i)
      (Boost.edge v e) = packet B (fun y => force B.energy y i) e := by
  rw [← transported_packet v B he]
  simp only [transportLayer,Function.comp_def,transported_force]

theorem packet_power (he : e.g.n ≠ 0) :
    packet (transportLayer v B) (Surface.power (transportLayer v B).energy) (Boost.edge v e) =
      packet B (Surface.power B.energy) e +
        dot (fun i => packet B (fun y => force B.energy y i) e) v := by
  have h := transported_packet v B he
    (fun y => Surface.power B.energy y + dot (force B.energy y) v)
  rw [← show Surface.power (transportLayer v B).energy =
      (fun y => Surface.power B.energy y + dot (force B.energy y) v) ∘
        Boost.chart v B.sheet.k.succ from funext (transported_power v B.energy)] at h
  rw [h]
  simp only [packet,encoded,dot,mul_add,Finset.mul_sum,mul_assoc]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_presents
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_stamp
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_chart
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_packet
#print axioms Kasumi.Impact.Atlas.Cylinder.packet_force
#print axioms Kasumi.Impact.Atlas.Cylinder.packet_power
