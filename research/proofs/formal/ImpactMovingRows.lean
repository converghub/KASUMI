import ImpactMovingMix

/-! One linear transformation governs the volume source, the face
source and the current of every conservation row, whether the field
satisfies the equations or not. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Finset
open Flow (Qty)

variable (c : Vec) {I : Type}

theorem row_mix (b : Body) (q : Qty) :
    Flow.row (body c b) q = carry c (fun k x => mix c q (fun r => Flow.row b r k x)) := by
  cases q with
  | mass => exact mass_body c b
  | impulse j => exact momentum_body c b j
  | caloric => exact thermal_body c b
  | energy =>
    rw [Flow.row,total_body]
    apply congrArg (carry c)
    funext k x
    simp only [mix,Flow.row,energyMix,addScaled,weighted,one_mul]
  | column k =>
    simp only [mix,Flow.row,Flow.solidOnly,column_body,show (body c b).solid = b.solid from rfl]
    split
    · rfl
    funext j x
    simp [carry]
  | strain j k =>
    simp only [mix,Flow.row,Flow.solidOnly,evolution_body,show (body c b).solid = b.solid from rfl]
    split
    · apply congrArg (carry c)
      funext k x
      simp only [addScaled,neg_mul,sub_eq_add_neg]
    funext i x
    simp [carry]

theorem flux_mix (i : I) (q : Qty) (m : Flow.State I) :
    Flow.flux i q (state c m) = carry c (fun k x => mix c q (fun r => Flow.flux i r m k x)) :=
  row_mix c (m.phase i) q

theorem source_mix [Fintype I] (i : I) (q : Qty) (m : Flow.State I) (x : X) :
    Flow.source i q (state c m) x = mix c q (fun r => Flow.source i r m (pull c x)) := by
  cases q with
  | caloric => exact caloric_source c x m i
  | mass | column => rfl
  | impulse j => simp only [Flow.source,Flow.production,mix,resistance_state,mul_zero,add_zero]
  | strain j k => simp only [Flow.source,Flow.production,mix,mul_zero,sub_zero]
  | energy =>
    simp only [Flow.source,Flow.production,mix,energySource_state,mul_zero,add_zero,
      mul_neg,sum_neg_distrib,dot,sub_eq_add_neg]

theorem right_hand_mix {g : Graph} (hg : g.n ≠ 0) (x : X) (l r : Body)
    (u : Flow.Rates) (q : Qty) :
    Flow.rightHand (graph c g) x (body c l) (body c r) (rates c u) q =
      mix c q (Flow.rightHand g (pull c x) l r u) := by
  cases q with
  | mass | caloric => rfl
  | impulse j => simp only [Flow.rightHand,mix,rates,mul_zero,add_zero]
  | energy =>
    simp only [Flow.rightHand,mix,rates,mul_zero,add_zero,dot,mul_comm (c _) (u.force _)]
  | column k =>
    simp only [Flow.rightHand,mix,Flow.transported,carrier c hg,charge c hg]
  | strain j k =>
    simp only [Flow.rightHand,mix,Flow.swept,Flow.transported,carrier c hg,charge c hg]
    simp only [body,Pi.add_apply]
    split <;> ring

theorem rhs_mix (J : Flow.Loads I) (i : I) (q : Qty) {e : Flow.Face I} (he : e.g.n ≠ 0) :
    Flow.rhs (loads c J) i q (edge c e) = mix c q (fun r => Flow.rhs J i r e) := by
  rw [Flow.rhs,loads_edge]
  have h := right_hand_mix c he (point (edge c e)) (e.l.phase i) (e.r.phase i) (J e i) q
  rw [edge_point c he] at h
  exact h

theorem regular_mix {p : Flow.Mesh I} {F : Qty → Flow.Face I → ℝ}
    (hf : ∀ q, RegularFaces (F q) p) (q : Qty) :
    RegularFaces (fun e => mix c q (fun r => F r e)) p := by
  induction p with
  | leaf => trivial
  | split g l r hl hr =>
    simp only [RegularFaces] at hf ⊢
    refine ⟨hl (fun k => (hf k).1),hr (fun k => (hf k).2.1),?_⟩
    exact nice_mix c q (u := fun k => F k ∘ meet g l r) fun k => (hf k).2.2

variable [Fintype I] {p : Flow.Mesh I} {J : Flow.Loads I}

theorem regular_data (hp : Spatial p) (h : Flow.RegularData p J) :
    Flow.RegularData (mesh c p) (loads c J) := by
  refine ⟨smooth_mesh c h.fluxes,fun i q => ?_,fun i q => ?_⟩
  · refine every_nice c (V := fun m x => mix c q (fun r => Flow.source i r m x))
      ?_ (fun x m => source_mix c i q m x)
    exact every_mono (Flow.every_all (h.bulk i)) fun m hm =>
      nice_mix c q (u := fun r => Flow.source i r m) hm
  exact regular_faces c hp (regular_mix c (h.faces i) q) fun _ => rhs_mix c J i q

theorem regular_data_iff (hp : Spatial p) :
    Flow.RegularData (mesh c p) (loads c J) ↔ Flow.RegularData p J := by
  refine ⟨fun h => ?_,regular_data c hp⟩
  simpa only [mesh_cancel,loads_cancel] using regular_data (-c) (spatial_mesh c hp) h

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.row_mix
#print axioms Kasumi.Impact.Atlas.Boost.flux_mix
#print axioms Kasumi.Impact.Atlas.Boost.source_mix
#print axioms Kasumi.Impact.Atlas.Boost.right_hand_mix
#print axioms Kasumi.Impact.Atlas.Boost.rhs_mix
#print axioms Kasumi.Impact.Atlas.Boost.regular_mix
#print axioms Kasumi.Impact.Atlas.Boost.regular_data
#print axioms Kasumi.Impact.Atlas.Boost.regular_data_iff
