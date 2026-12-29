import ImpactRimEntropyStrict

/-! The continuation agrees with the physical current on closed
chamber walls, including height two. This permits the use of the
unweighted flux theorem with the original one-sided traces. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

open Control

variable (r : Rig) (f : Profile) (c : Arc) (i : Bool)
variable (ws : List Wall) {φ : Scalar}

theorem continued_net (h : ∀ z ∈ Function.support φ, z ∈ closure (cell ws) → z 2 ≤ 2) :
    net (mesh r f c) (continuedCurrent r c i) ws φ =
      net (mesh r f c) (entropyCurrent r c i) ws φ := by
  induction ws generalizing φ with
  | nil => rfl
  | cons w ws ih =>
    simp only [net]
    congr 1
    · unfold outgoing
      congr 1
      apply integral_congr_ae
      filter_upwards [face_closed w ws] with y hy
      by_cases hz : φ (face w.g y) = 0
      · simp [hz]
      by_cases hv : y ∈ visible w ws
      · have he := h _ hz (hy hv)
        simp only [Control.inside,indicator_of_mem hv,Atlas.actual,normal,Wedge.work,
          continued_eq r c i _ _ he]
      simp [Control.inside,hv]
    apply ih
    intro z hz hc
    have ht := Atlas.inside (Subset.refl (Function.support φ)) hz
    exact h _ ht.1 ((side_open w.g w.s).inter_closure ⟨ht.2,hc⟩)

theorem entropy_net (hk : IsCompact (closure (cell ws))) (ha : cell ws ⊆ domain r c) :
    net (mesh r f c) (entropyCurrent r c i) ws (fun _ => 1) =
      Flow.component (mesh r f c) (volumeEntropy i) (Control.unit ws) +
        surface (mesh r f c) (jump (entropyCurrent r c i)) (Control.unit ws) := by
  have he : closure (cell ws) ⊆ {z : X | z 2 ≤ 2} :=
    closure_minimal (fun _ hz => (ha hz).1.2.2.le)
      (isClosed_le (continuous_apply _) continuous_const)
  rw [←continued_net r f c i ws (fun _ _ hz => he hz),
    exact_flux (entropy_smooth i r f c) hk]
  exact entropy_components r f c i (unit_nice ws) (unit_compact hk) (unit_support.trans ha)

theorem entropy_outflow (hc : Rail.criticalSlip r ≤ r.d.V)
    (hk : IsCompact (closure (cell ws))) (ha : cell ws ⊆ domain r c) :
    0 ≤ net (mesh r f c) (entropyCurrent r c i) ws (fun _ => 1) := by
  rw [entropy_net r f c i ws hk ha]
  obtain ⟨hv,hj⟩ := entropy_nonneg r f c i hc (unit_support.trans ha) (unit_nonneg ws)
  exact add_nonneg hv hj

variable {r c ws} {a b : ℝ}

theorem entropy_sample (hc : Rail.criticalSlip r ≤ r.d.V) (h : Sample r c ws a b) :
    0 < net (mesh r f c) (entropyCurrent r c i) (slab a b ws) (fun _ => 1) := by
  rw [entropy_net r f c i _ h.compact h.inside]
  exact add_pos (entropy_volume_pos r f c i (sees h) (unit_support.trans h.inside))
    (entropy_surface_pos r f c i hc (sees h) (unit_support.trans h.inside))

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.continued_net
#print axioms Kasumi.Impact.Atlas.Rim.entropy_net
#print axioms Kasumi.Impact.Atlas.Rim.entropy_outflow
#print axioms Kasumi.Impact.Atlas.Rim.entropy_sample
