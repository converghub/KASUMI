import ImpactTrackingLensTriplet
import ImpactTrackingLensEnergy

/-! Every horizontal time slice of the conventional moving box has the same calibrated caloric content. Both cold pieces and the two unit conducting layers are integrated separately. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) (j : Bool)
variable {T L a b : ℝ}


open Rail.AppMaterial (bounds tracking)

def energyStack (r : Rig) (c : Arc) (j : Bool) :=
  stackValue c (fun _ => 2 * airEnergy r j) (fun _ => 2 * (airEnergy r j + Rim.gap c))
    (fun _ => 2 * layerEnergy r j) (fun _ => 2 * layerEnergy r j)

def areaCold (c : Arc) := c.R * (2 + c.R)
def areaLower (c : Arc) := Rail.ArcProfile.lowerArea c.R

def sectionEnergy (r : Rig) (c : Arc) (j : Bool) :=
  airEnergy r j * (areaCold c - areaLower c) +
    (airEnergy r j + Rim.gap c) * areaLower c + 2*c.R*layerEnergy r j

def initialEnergy (r : Rig) (c : Arc) (L : ℝ) :=
  2 * L * ((airEnergy r false + airEnergy r true) * areaCold c +
    2*Rim.gap c * areaLower c + 2*c.R*(layerEnergy r false + layerEnergy r true))

theorem stored_stack (x : X) :
    current (select (Rim.stack r f c j) x) 0 x = energyStack r c j (x 3,x 2) := by
  simp only [Rim.stack,Rim.lower,Rail.top,energyStack,stackValue,select,Rim.level_eq,
    Rail.plane_level,sub_nonpos]
  split_ifs <;> first | exact (beam r f j x).1 | exact (offset_beam r f c j x).1 |
    exact (hot_beam r j true x).1 | exact (hot_beam r j false x).1

theorem stored_mask (x : Vec) :
    stored r f c (bounds c L) 0 x =
      (Ioo (-L) L).indicator (fun u => if u ≤ 0 then window c (energyStack r c false) (x 2,x 1)
        else window c (energyStack r c true) (x 2,x 1)) (x 0) := by
  classical
  have he : face (Control.plane 0 0) x = ![0,x 0,x 1,x 2] := by
    funext k
    fin_cases k <;> rfl
  rw [stored,he,indicator_apply,indicator_apply]
  simp only [bounds,box,cell,after_eq,before_eq,mem_setOf_eq,mem_inter_iff,mem_univ,and_true,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,mem_Ioo,readout,
    Rim.mesh,select,Curved.shock_level,mul_zero,sub_zero]
  by_cases h : x 0 ≤ 0
  · simp only [if_pos h,stored_stack,window,indicator_apply,mem_prod,mem_Ioo,
      Rail.ArcProfile.lowerY,Matrix.cons_val]
    split_ifs <;> tauto
  simp only [if_neg h,stored_stack,window,indicator_apply,mem_prod,mem_Ioo,
    Rail.ArcProfile.lowerY,Matrix.cons_val]
  split_ifs <;> tauto

theorem constant_reading (U : Set (ℝ × ℝ)) (a : ℝ) :
    Rail.ArcProfile.reading U (fun _ => a) = a * Rail.ArcProfile.reading U (fun _ => 1) := by
  simp only [Rail.ArcProfile.reading,←integral_const_mul,mul_one]

theorem energy_stack :
    Integrable (window c (energyStack r c j)) (volume.prod volume) ∧
      (∫ p, window c (energyStack r c j) p ∂(volume.prod volume)) = 2 * sectionEnergy r c j := by
  unfold energyStack
  exact ⟨(pieces c continuous_const continuous_const continuousOn_const continuousOn_const).1,
    (pieces c continuous_const continuous_const continuousOn_const continuousOn_const).2.trans (by
      rw [sectionValue,constant_reading (Rail.ArcProfile.above c.R) (2 * airEnergy r j),
        constant_reading (Rail.ArcProfile.lower c.R) (2 * (airEnergy r j + Rim.gap c)),
        Rail.ArcProfile.partition c.radius continuous_const,Rail.ArcProfile.area c.radius,
        Rail.ArcProfile.lower_area c.radius,intervalIntegral.integral_const,
        intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,sectionEnergy,areaCold,areaLower]
      ring)⟩

theorem endpoint (hL : 0 < L) {w : Wall} {t : ℝ} (hw : w.g = Control.plane 0 t) :
    slice (Rim.mesh r f c) current (tracking r c L) w =
      2*L*(sectionEnergy r c false + sectionEnergy r c true) := by
  change slice (Rim.mesh r f c) current (Boost.walls (travel r) (bounds c L)) w = _
  rw [stored_slice _ _ _ Rail.AppMaterial.spatial (box_stationary c) hw]
  simp_rw [stored_mask]
  rw [two_halves hL (energy_stack r c false).1 (energy_stack r c true).1,
    (energy_stack r c false).2,(energy_stack r c true).2]
  ring

theorem endpoint_values (hL : 0 < L) {S : Reinforced.Material}
    (hp : Every (Reinforced.Fits S) (Rim.mesh r f c)) (T q : ℝ) :
    let d := Rail.Window.report r f c S (tracking r c L) 0 T q
    d.first = initialEnergy r c L ∧ d.last = 2*L*(sectionEnergy r c false + sectionEnergy r c true) := by
  dsimp only
  rw [unchanged hp]
  change slice _ current _ (lower 0 0) = _ ∧ slice _ current _ (upper 0 T) = _
  rw [endpoint _ _ _ hL (show (lower 0 0).g = Control.plane 0 0 from rfl),
    endpoint _ _ _ hL (show (upper 0 T).g = Control.plane 0 T from rfl)]
  refine ⟨?_,rfl⟩
  unfold sectionEnergy initialEnergy
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.stored_stack
#print axioms Kasumi.Impact.Atlas.TrackingLens.stored_mask
#print axioms Kasumi.Impact.Atlas.TrackingLens.constant_reading
#print axioms Kasumi.Impact.Atlas.TrackingLens.energy_stack
#print axioms Kasumi.Impact.Atlas.TrackingLens.endpoint
#print axioms Kasumi.Impact.Atlas.TrackingLens.endpoint_values
