import ImpactCylinderRimCross

/-! Actual incoming and outgoing traces at an interior gas point on the
moving shock. Laboratory and normal Mach numbers are read from these
fields, including the translated tangential velocity. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Crossing (gas up down)

def wavePoint (t z : ℝ) : X := Boost.pull (-v) ![t,r.D*t,-1/2,z]
def waveChart (t z : ℝ) := Boost.chart (-v) 1 ![t,-1/2,z]

def waveFace (t z : ℝ) :=
  meet (Boost.graph v (shock r.D))
    (Boost.mesh v (Rim.stack r f c false))
    (Boost.mesh v (Rim.stack r f c true)) (waveChart v t z)

theorem wave_point (t z : ℝ) : point (waveFace r f c v t z) = wavePoint r v t z := by
  apply Function.LeftInverse.injective (Boost.pull_cancel v)
  change Boost.pull v (face (Boost.graph v (shock r.D)) (waveChart v t z)) =
    Boost.pull v (wavePoint r v t z)
  have h : (shock r.D).n = 1 := rfl
  rw [Boost.face_graph v (g := shock r.D) (show (1 : Slot) ≠ 0 by decide),h,waveChart,
    Boost.chart_neg,Curved.shock_face,wavePoint,Boost.pull_neg]
  rfl

theorem wave_adjacent (t z s : ℝ) :
    near (Boost.graph v (shock r.D)) s (Boost.mesh v (Rim.stack r f c j))
      (waveChart v t z) = Boost.state v (Rail.air r j f) := by
  have hx : (shock r.D).n ≠ 0 := show (1 : Slot) ≠ 0 by decide
  have h : (shock r.D).n = 1 := rfl
  have hs : Boost.Spatial (Rim.stack r f c j) :=
    ⟨by decide,⟨show (2 : Slot) ≠ 0 by decide,trivial,trivial⟩,⟨by decide,trivial,trivial⟩⟩
  rw [Boost.near_mesh v hx s hs,h,waveChart,Boost.chart_neg,
    Rim.adjacent,Rail.adjacent,Curved.shock_face,Rim.level_eq]
  have hc := height_lt _ c.radius z
  simp [show ¬ -1/2 - height c.R z ≤ 0 by linarith,show (-1:ℝ)/2 ≤ 0 by norm_num]

theorem wave_traces (t z : ℝ) :
    (waveFace r f c v t z).l.phase i =
      Boost.body v (Crossing.branch f r.p (up r.p) r.D) ∧
    (waveFace r f c v t z).r.phase i =
      Boost.body v (Crossing.branch f r.p (down r.p) r.D) := by
  simp only [waveFace,meet,wave_adjacent]
  exact ⟨rfl,rfl⟩

theorem wave_location {t z : ℝ} (ht : 0 < t) (hu : t < r.d.ν / r.d.k)
    (hz : |z| < c.R/2) :
    point (waveFace r f c v t z) ∈ strip r c v ∧
    level (Boost.graph v (shock r.D)) (point (waveFace r f c v t z)) = 0 ∧
    0 < level (graph (moving c.R c.radius v)) (point (waveFace r f c v t z)) := by
  rw [wave_point,wavePoint,strip,mem_preimage,Boost.pull_neg,
    Boost.level_graph v (g := shock r.D) (show (1 : Slot) ≠ 0 by decide),moving_graph,
    Boost.level_graph v (g := graph (sheet c.R c.radius)) (show (2 : Slot) ≠ 0 by decide)]
  simp only [Function.comp_apply,Boost.pull_neg]
  refine ⟨⟨⟨ht,(lt_div_iff₀' r.d.stiffness).mp hu,by change (-1:ℝ)/2 < 2; norm_num⟩,hz⟩,
    ?_,?_⟩
  · simp [Curved.shock_level]
  change 0 < -1/2 - height c.R z
  linarith [height_lt _ c.radius z]

theorem wave_contact (t z : ℝ) :
    Flow.Contacts (traction r f c v) (waveFace r f c v t z) := by
  have hx : (shock r.D).n ≠ 0 := show (1 : Slot) ≠ 0 by decide
  have h : (shock r.D).n = 1 := rfl
  have hs : Boost.Spatial (Rim.stack r f c false) ∧ Boost.Spatial (Rim.stack r f c true) :=
    (spatial r f c).2
  rw [waveFace,Boost.meet_mesh v hx hs.1 hs.2,h,waveChart,Boost.chart_neg]
  apply Boost.contacts v (show (1 : Slot) ≠ 0 by decide)
  exact Rim.at_front r f c _ (by rw [Curved.shock_face]; change (-1:ℝ)/2 < 2; norm_num)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.wave_point
#print axioms Kasumi.Impact.Atlas.Cylinder.wave_adjacent
#print axioms Kasumi.Impact.Atlas.Cylinder.wave_traces
#print axioms Kasumi.Impact.Atlas.Cylinder.wave_location
#print axioms Kasumi.Impact.Atlas.Cylinder.wave_contact
