import ImpactCylinderRimLayer

/-! Frame covariance of distributional surface balance on spatial atlases.
Neither the chart normals nor the number of layers need agree with the phase data. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {I β : Type} (v : Vec) {p : Flow.Mesh I} {J : Flow.Loads I} {A : Set X}
  {W : β → Surface.Layer (Flow.State I)} {e : Flow.Face I}

variable [Fintype I] [Fintype β]

theorem total_power_frame (J : Flow.Loads I) (e : Flow.Face I) :
    Flow.combined (Boost.loads v J) .energy (Boost.edge v e) =
      Flow.combined J .energy e + dot (fun i => Flow.combined J (.impulse i) e) v := by
  simp only [Flow.combined,Flow.rhs,Flow.rightHand,Boost.loads_edge,Boost.rates,
    Finset.sum_add_distrib,dot,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun b i => (J e b).force i * v i)]

omit [Fintype I] in
theorem surface_power_frame (W : β → Surface.Layer (Flow.State I)) (he : e.g.n ≠ 0) :
    (∑ b, packet (transportLayer v (W b)) (Surface.power (transportLayer v (W b)).energy)
      (Boost.edge v e)) =
    (∑ b, packet (W b) (Surface.power (W b).energy) e) +
    dot (fun i => ∑ b, packet (W b) (fun y => force (W b).energy y i) e) v := by
  simp only [packet_power v _ he, Finset.sum_add_distrib,dot,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun b i => packet (W b) (fun y => force (W b).energy y i) e * v i)]

theorem attachment_frame (he : e.g.n ≠ 0) :
    Attached (Boost.loads v J) (transportLayer v ∘ W) (Boost.edge v e) ↔ Attached J W e := by
  have hm (i : Axis) : Flow.combined (Boost.loads v J) (.impulse i) (Boost.edge v e) =
      Flow.combined J (.impulse i) e := by
    simp only [Flow.combined,Flow.rhs,Flow.rightHand,Boost.loads_edge,Boost.rates]
  simp only [Attached,Function.comp_apply,hm,packet_force v _ he,total_power_frame,
    surface_power_frame v W he]
  apply and_congr_right
  intro h
  simp only [h,add_left_inj]

theorem attached_frame_iff (hp : Boost.Spatial p) :
    OnEdges (Attached (Boost.loads v J) (transportLayer v ∘ W)) (Boost.mesh v p)
      (Boost.pull v ⁻¹' A) ↔ OnEdges (Attached J W) p A := by
  constructor
  · intro h
    have hh := Boost.edges_mesh (-v) (Q := Attached J W) (Boost.spatial_mesh v hp) h
      (fun g hg he => (attachment_frame v (e := Boost.edge (-v) g) hg).mp (by
        rwa [Boost.edge_add,neg_add_cancel,Boost.edge_zero]))
    rwa [Boost.mesh_cancel,Boost.preimage_cancel] at hh
  exact fun h => Boost.edges_mesh v hp h (fun _ he hn => (attachment_frame v he).mpr hn)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.total_power_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.surface_power_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.attachment_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.attached_frame_iff
