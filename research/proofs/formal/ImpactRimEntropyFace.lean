import ImpactRimEntropyBulk

/-! Normal traces use the actual moving frame. The cylindrical contact
and the free plane are entropy neutral. The sliding contact carries the
temperature-weighted heat jump, not merely the mechanical slip power. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X) (y : Vec)

theorem entropy_normal (m : Flow.State Bool) {g : Graph} {n : Vec} {D a : ℝ}
    (h : Flow.Frame g x n D a) :
    normal (entropyCurrent r c i) g m x =
      a * (Interface.rate (m.phase i) x n D * specificEntropy r c i m x +
        Interface.entropyFlux (m.phase i) x n) := by
  change Flow.through g x (entropyCurrent r c i m) = _
  unfold entropyCurrent
  rw [Flow.area_normal h,Interface.normal_add,Interface.normal_mul,Interface.normal_mass]
  simp only [Interface.normal,Fin.cases_succ,Fin.cases_zero,zero_div,mul_zero,sub_zero,
    Interface.entropyFlux,dot,Finset.sum_div,mul_div_assoc]

theorem planar_entropy (a : ℝ) (m : Flow.State Bool) (hv : (m.phase i).v x 1 = 0) :
    normal (entropyCurrent r c i) (plane a) m x =
      Interface.entropyFlux (m.phase i) x Rail.transverse := by
  rw [entropy_normal r c i x m (Rail.plane_frame x a),Interface.rate,Rail.component,hv]
  simp

theorem arc_entropy : jump (entropyCurrent r c i) (arcFace r f c j y) = 0 := by
  change Wedge.work (level (graph c)) (entropyCurrent r c i (air r j f)) _ -
    Wedge.work (level (graph c)) (entropyCurrent r c i (liquid r f c j)) _ = 0
  rw [(air_current f r c i j).2,(liquid_current f r c i j).2,sub_self]

theorem free_entropy : jump (entropyCurrent r c i) (freeFace r f c j y) = 0 := by
  change normal (entropyCurrent r c i) (plane 0) (near (plane 0) 1 (top r j) y)
    (face (plane 0) y) - normal (entropyCurrent r c i) (plane 0)
    (near (plane 0) (-1) (lower r f c j) y) (face (plane 0) y) = 0
  rw [Rail.neighbour,neighbour,planar_entropy r c i _ _ _ rfl,
    planar_entropy r c i _ _ _ (mul_zero _)]
  exact Rail.free_entropy r f i j _ (Rail.plane_height _ _)

theorem slip_entropy : jump (entropyCurrent r c i) (slipFace r j y) =
    Rail.slipEntropy r i j (face (plane 1) y) := by
  change normal (entropyCurrent r c i) (plane 1) (layers r true j) (face (plane 1) y) -
    normal (entropyCurrent r c i) (plane 1) (layers r false j) (face (plane 1) y) = _
  rw [planar_entropy r c i _ _ _ rfl,planar_entropy r c i _ _ _ rfl]
  rfl

theorem stack_entropy (hc : Rail.criticalSlip r ≤ r.d.V) {A : Set X} (ha : A ⊆ domain r c) :
    OnEdges (fun e => 0 ≤ jump (entropyCurrent r c i) e) (stack r f c j) A := by
  refine ⟨⟨trivial,trivial,Eventually.of_forall fun z _ => (arc_entropy r f c i j z).ge⟩,
    ⟨trivial,trivial,Eventually.of_forall fun z hz => ?_⟩,
    Eventually.of_forall fun z _ => (free_entropy r f c i j z).ge⟩
  exact (Rail.slip_entropy_above r hc i j _ (ha hz.1).1.1 (Rail.plane_height _ _)).le.trans_eq
    (slip_entropy r c i j z).symm

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.entropy_normal
#print axioms Kasumi.Impact.Atlas.Rim.planar_entropy
#print axioms Kasumi.Impact.Atlas.Rim.arc_entropy
#print axioms Kasumi.Impact.Atlas.Rim.free_entropy
#print axioms Kasumi.Impact.Atlas.Rim.slip_entropy
#print axioms Kasumi.Impact.Atlas.Rim.stack_entropy
