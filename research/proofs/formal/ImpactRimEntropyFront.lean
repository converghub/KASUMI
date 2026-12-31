import ImpactRimEntropyFace

/-! A single shock meets four distinct materials. The insulated
pair has the same entropy flux. On the sheared branches the positive
production is the mass flux times the actual specific entropy rise. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (b i j : Bool) (x : X) (y : Vec)

theorem layer_normal :
    normal (entropyCurrent r c i) (shock r.D) (layers r b j) x =
      (r.material b).Z r.o.d * Rail.entropy (Rail.phase r b j) (Rail.factor i x) := by
  have hq : dot Crossing.ν (((layers r b j).phase i).q x) = 0 :=
    Rail.insulated r.d (Rail.phase r b j) (Rail.speed r j) (Rail.stretchJ r j) b i x
  have he : Interface.rate ((layers r b j).phase i) x Crossing.ν r.D =
      (r.material b).Z r.o.d := by
    cases j
    · have h := Rail.pre_flux r.d (r.material b) (Rail.initial r) b i x (δ := r.o.d)
      rw [Rail.plane_speed] at h
      exact h
    have h := Rail.post_flux r.d (r.material b) (Rail.initial r) b i x r.o.rise.le
    rw [Rail.plane_speed,Rail.branch_speed,(r.fits b).r] at h
    exact h
  rw [entropy_normal r c i x _ (Curved.shock_frame r.D x),he,layer_entropy,
    Interface.entropyFlux,hq,zero_div,add_zero,one_mul]

theorem layer_front :
    normal (entropyCurrent r c i) (shock r.D) (layers r b true) x -
      normal (entropyCurrent r c i) (shock r.D) (layers r b false) x =
        (r.material b).production r.o.d / Rail.factor i x := by
  rw [layer_normal,layer_normal,←mul_sub]
  change _ * (Rail.entropy ((r.material b).post r.o.d r.o.rise.le) _ -
    Rail.entropy (r.material b) _) = _
  rw [Rail.entropy_rise,Fluid.production]
  ring

theorem layer_front_pos (hy : x 2 < 2) :
    0 < normal (entropyCurrent r c i) (shock r.D) (layers r b true) x -
      normal (entropyCurrent r c i) (shock r.D) (layers r b false) x := by
  rw [layer_front]
  exact div_pos ((r.material b).production_pos r.o.rise) (Rail.factor_pos i x hy)

theorem front_entropy (hy : face (shock r.D) y 2 < 2) :
    0 < jump (entropyCurrent r c i) (longitudinalFace r f c y) := by
  change 0 < normal (entropyCurrent r c i) (shock r.D)
    (near (shock r.D) 1 (stack r f c true) y) (face (shock r.D) y) -
    normal (entropyCurrent r c i) (shock r.D)
      (near (shock r.D) (-1) (stack r f c false) y) (face (shock r.D) y)
  rw [adjacent,adjacent]
  split
  · rw [normal,normal,(liquid_current f r c i true).2,(liquid_current f r c i false).2]
    exact cold_front f r.p r.D _
  rw [Rail.adjacent,Rail.adjacent]
  split
  · rw [normal,normal,(air_current f r c i true).2,(air_current f r c i false).2]
    exact cold_front f r.p r.D _
  split <;> exact layer_front_pos _ _ _ _ _ hy

theorem entropy_edges (hc : Rail.criticalSlip r ≤ r.d.V) :
    OnEdges (fun e => 0 ≤ jump (entropyCurrent r c i) e) (mesh r f c) (domain r c) :=
  ⟨stack_entropy r f c i false hc inter_subset_left,
    stack_entropy r f c i true hc inter_subset_left,
    Eventually.of_forall fun z hz => (front_entropy r f c i z hz.1.2.2).le⟩

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.layer_normal
#print axioms Kasumi.Impact.Atlas.Rim.layer_front
#print axioms Kasumi.Impact.Atlas.Rim.layer_front_pos
#print axioms Kasumi.Impact.Atlas.Rim.front_entropy
#print axioms Kasumi.Impact.Atlas.Rim.entropy_edges
