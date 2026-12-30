import ImpactRailRig

/-! All interface conditions are pointwise, including the limiting
longitudinal and transverse traces on the two intersection lines. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

variable (r : Rig) (f : Profile) (b i j : Bool) (x : X)

def plane (a : ℝ) := Curved.wall ⟨fun _ => a,contDiff_const⟩
def frontRate :=
  Flow.physical 1 (stressRise r - r.o.loss (r.material b).g.γ)
    (r.o.loss (r.material b).g.γ) 0 0 0
def slipRate := Flow.physical 1 0 0 (frictionHeat r j) 0 0

def Adjoins (g : Graph) (y : X) (l t : Flow.State Bool) (h : Flow.Rates) :=
  ∀ n, Flow.SameMaterial g y (l.phase n) (t.phase n) ∧
    Flow.Joint g y (l.phase n) (t.phase n) h ∧
    Flow.Compatible g y (l.phase n) (t.phase n)

theorem plane_frame (a : ℝ) : Flow.Frame (plane a) x transverse 0 1 := by
  refine ⟨one_pos,unit,fun l => ?_,?_⟩
  · fin_cases l <;> simp +decide [plane,Flow.space,Curved.wall_dx,basis,
      Pi.single_apply,transverse]
  simp +decide [plane,Flow.speed,Curved.wall_dx,basis,Pi.single_apply]

theorem carrier_free (a : ℝ) (L : Body) (h : L.v x 1 = 0) :
    Flow.carrier (plane a) x L = 0 := by
  rw [Flow.carrier,Flow.area_normal (plane_frame x a),Interface.normal_mass,Interface.rate,
    component,h,sub_zero,mul_zero,mul_zero]

theorem free_join (hy : x 2 = 0) :
    Adjoins (plane 0) x (air r j f) (layers r false j) Flow.silent := by
  intro n
  refine ⟨fun _ => rfl,?_,fun _ h => False.elim (Bool.false_ne_true h)⟩
  have h := Flow.Joint.moving (plane_frame x 0)
    (free_law r.d (phase r false j) (speed r j) (stretchJ r j) n x f r.p
      (sideState r j) r.D hy (phase_pressure r false j))
  simpa [Flow.physical,Flow.silent] using h

theorem slip_join (hy : x 2 = 1) :
    Adjoins (plane 1) x (layers r false j) (layers r true j) (slipRate r j) := by
  intro n
  have hz : Flow.carrier (plane 1) x ((layers r false j).phase n) = 0 :=
    carrier_free x 1 _ rfl
  refine ⟨fun h => False.elim (h hz),?_,fun h => False.elim (h hz)⟩
  rw [slipRate,←lip_heat r false]
  exact Flow.Joint.moving (plane_frame x 1)
    (slide_pair r.d (phase r false j) (speed r j) (stretchJ r j) n x hy
      (phase r true j) ((phase_density r true j).trans (phase_density r false j).symm)
      ((phase_pressure r true j).trans (phase_pressure r false j).symm))

theorem gas_join :
    Adjoins (shock r.D) x (air r false f) (air r true f)
      (Curved.waveRate f r.p r.D x) :=
  fun _ => ⟨fun _ => rfl,Curved.shock_joint f r.p r.D x,
    fun _ h => False.elim (Bool.false_ne_true h)⟩

theorem material_join (hy : x 2 < 2) :
    Adjoins (shock r.D) x (layers r b false) (layers r b true) (frontRate r b) := by
  intro n
  have e := longitudinal r.d (r.material b) (initial r) b n x r.o.rise hy
  rw [plane_speed,branch_speed,(r.fits b).r,work_split,(r.fits b).heat] at e
  refine ⟨fun _ => rfl,Flow.Joint.moving (Curved.shock_frame r.D x) e,?_⟩
  intro _ _ l k
  have t := hadamard r.d (r.material b) (initial r) b n x r.o.rise.le k l
  rw [plane_speed,branch_speed,(r.fits b).r] at t
  have h := Curved.shock_frame r.D x
  have hn : Flow.space (shock r.D) x = axis := funext fun j => (h.spatial j).trans (one_mul _)
  rw [hn,h.temporal,one_mul,Piola.mass_normal,Interface.column_reference,mul_comm
    (Interface.reference _ _ _ _)]
  exact t

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.plane_frame
#print axioms Kasumi.Impact.Atlas.Rail.carrier_free
#print axioms Kasumi.Impact.Atlas.Rail.free_join
#print axioms Kasumi.Impact.Atlas.Rail.slip_join
#print axioms Kasumi.Impact.Atlas.Rail.gas_join
#print axioms Kasumi.Impact.Atlas.Rail.material_join
