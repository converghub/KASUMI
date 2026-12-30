import ImpactTrackingLensEntropyColumn

/-! Disintegration of the four-dimensional entropy source in the actual moving chamber. The local column formula integrates before the change of axial coordinates. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (tracking)
open Film (sign)
variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) {T L : ℝ}


theorem height_first (F : X → ℝ) (hi : Integrable F volume) :
    (∫ x, F x) = ∫ y : Vec, ∫ z : ℝ, F ![y 0,y 1,z,y 2] := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Slot => ℝ) 2).symm
  have ep : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Slot => ℝ) 2).symm _
  have hj := (ep.integrable_comp_emb e.measurableEmbedding).mpr hi
  rw [Measure.volume_eq_prod] at hj
  rw [← ep.integral_comp',Measure.volume_eq_prod,integral_prod_symm (fun p => F (e p)) hj]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun z => ?_)
  have he : e (z,y) = ![y 0,y 1,z,y 2] := by
    funext k
    fin_cases k <;> rfl
  exact congrArg F he

def thermalColumn (r : Rig) (i : Bool) (x : Vec) :=
  massTemp r (downstream (x 1)) * entropyRate r i (x 0)

def entropySource (r : Rig) (f : Profile) (c : Arc) (i : Bool) (L T : ℝ) (x : X) :=
  bulk (Rim.mesh r f c) (Rim.volumeEntropy i) x *
    Control.unit (slab 0 T (tracking r c L)) x

theorem physical_cut (L T : ℝ) (x : Vec) (y : ℝ) :
    ![x 0,x 1,y,x 2] ∈ cell (slab 0 T (tracking r c L)) ↔
      Boost.chart (travel r) 2 x ∈ column T L (Ioo (-(c.R/2)) (c.R/2)) ∧
      y ∈ Ioo (-2-c.R) 2 := by
  rw [Rail.AppMaterial.geometry,seam_chart]
  simp only [column,mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    mem_Ioo,abs_lt]
  tauto

theorem bulk_column (same : r.material true = r.material false)
    (L T : ℝ) (x : Vec) :
    (∫ y, entropySource r f c i L T ![x 0,x 1,y,x 2]) =
    (column T L (Ioo (-(c.R/2)) (c.R/2))).indicator
      (thermalColumn r i) (Boost.chart (travel r) 2 x) := by
  classical
  by_cases h : Boost.chart (travel r) 2 x ∈ column T L (Ioo (-(c.R/2)) (c.R/2))
  · rw [indicator_of_mem h]
    have he (y : ℝ) : entropySource r f c i L T ![x 0,x 1,y,x 2] =
        massTemp r (downstream (x 1-r.D*x 0))*generatedColumn r i (x 0) y := by
      let p : X := ![x 0,x 1,y,x 2]
      have hs : select (Rim.mesh r f c) p =
          select (Rim.stack r f c (downstream (x 1-r.D*x 0))) p := by
        simp only [Rim.mesh,select,Curved.shock_level,p,Matrix.cons_val_zero,Matrix.cons_val_one,
          downstream]
        split <;> rfl
      have hu : Control.unit (slab 0 T (tracking r c L)) p =
          (Ioo (-2-c.R) 2).indicator (fun _ => (1:ℝ)) (p 2) := by
        rw [Control.unit,indicator_apply,indicator_apply]
        simp only [p,physical_cut,h,true_and,Matrix.cons_val]
      change Rim.volumeEntropy i (select (Rim.mesh r f c) p) p *
        Control.unit (slab 0 T (tracking r c L)) p = _
      rw [hu,hs,entropy_profile _ _ _ _ _ same]
      rfl
    simp_rw [he]
    rw [integral_const_mul,column_balance,thermalColumn,seam_chart]
    rfl
  rw [indicator_of_not_mem h]
  have hz (y : ℝ) : entropySource r f c i L T ![x 0,x 1,y,x 2] = 0 := by
    have hn := mt (fun hh => ((physical_cut r c L T x y).mp hh).1) h
    rw [entropySource,Control.unit,indicator_of_not_mem hn,mul_zero]
  simp only [hz,integral_zero]

def entropyTop (r : Rig) (c : Arc) (i : Bool) (L T : ℝ) :=
  massOverTemp r c L * topCurrent r i T / (2 + sign i)

def entropyBulk (r : Rig) (c : Arc) (i : Bool) (L T : ℝ) :=
  entropyTop r c i L T - entropySlip r c i L T

theorem entropy_bulk (same : r.material true = r.material false)
    (hL : 0 < L) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    Flow.component (Rim.mesh r f c) (Rim.volumeEntropy i)
      (Control.unit (slab 0 T (tracking r c L))) = entropyBulk r c i L T := by
  have s : Rim.Sample r c (tracking r c L) 0 T := Rail.AppMaterial.moving hL hT ht
  have hi : Integrable (entropySource r f c i L T) volume := Rim.volume_entropy_able r f c i
    (unit_nice _) (unit_compact s.compact) (unit_support.trans s.inside)
  change (∫ x, entropySource r f c i L T x) = _
  rw [height_first _ hi]
  simp_rw [bulk_column _ _ _ _ same]
  rw [Boost.chart_integral,flat_column (H := thermalColumn r i) hL T _ measurableSet_Ioo (massTemp r) (entropyRate r i)
    (fun _ _ => rfl),Real.volume_real_Ioo,max_eq_left (by linarith [c.radius]),
    column_time _ _ hT]
  unfold entropyBulk entropyTop entropySlip massOverTemp throughSlip
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.height_first
#print axioms Kasumi.Impact.Atlas.TrackingLens.physical_cut
#print axioms Kasumi.Impact.Atlas.TrackingLens.bulk_column
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_bulk
