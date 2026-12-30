import ImpactCylinderRimSample

/-! When the shock is fixed in the co-moving frame, the caloric storage
is time-independent even though every heat integral is strictly positive.
Heat leaves through the control walls. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

variable {r} {T a b : ℝ}

theorem fixed_selection (hD : r.D = 0) {x y : X}
    (hx : x 1 = y 1) (hy : x 2 = y 2) (hz : x 3 = y 3) :
    select (Rim.mesh r f c) x = select (Rim.mesh r f c) y := by
  simp only [Rim.mesh,Rim.stack,Rim.lower,Rail.top,select,Rim.level_eq,Rail.plane_level,
    Curved.shock_level,hD,hx,hy,hz,zero_mul]

theorem stored_all (r : Rig) {x y : X} (hy : x 2 = y 2) :
    Every (fun m => current m 0 x = current m 0 y) (Rim.mesh r f c) := by
  have lower (j : Bool) : current (Rim.liquid r f c j) 0 x =
      current (Rim.liquid r f c j) 0 y := by
    simp only [current,thermal,mass,Fin.cases_zero,Rim.liquid,Offset.region,Film.mirror,
      Offset.branch,Crossing.branch,Crossing.temp,Crossing.density,hy]
  have air (j : Bool) : current (Rail.air r j f) 0 x = current (Rail.air r j f) 0 y := by
    simp only [current,thermal,mass,Fin.cases_zero,Rail.air,Film.mirror,
      Crossing.branch,Crossing.temp,Crossing.density,hy]
  have layer (j b : Bool) : current (Rail.layers r b j) 0 x = current (Rail.layers r b j) 0 y := by
    simp only [current,thermal,mass,Fin.cases_zero,Rail.layers,Rail.pair,Rail.body]
  have stack (j : Bool) : Every (fun m => current m 0 x = current m 0 y) (Rim.stack r f c j) :=
    ⟨⟨lower j,air j⟩,layer j false,layer j true⟩
  exact ⟨stack false,stack true⟩

theorem same_slice (hD : r.D = 0) (t : ℝ) (y : Vec) :
    (cell (sides r c T a b)).indicator (readout (Rim.mesh r f c) current 0) (face (Control.plane 0 t) y)
      = (cell (sides r c T a b)).indicator (readout (Rim.mesh r f c) current 0)
        (face (Control.plane 0 0) y) := by
  let x := face (Control.plane 0 t) y
  let z := face (Control.plane 0 0) y
  have he (k : Axis) : x k.succ = z k.succ :=
    (Boost.ins_zero_succ t y k).trans (Boost.ins_zero_succ 0 y k).symm
  have hh : x ∈ cell (sides r c T a b) ↔ z ∈ cell (sides r c T a b) := by
    have h₁ : x 1 = z 1 := he 0
    have h₂ : x 2 = z 2 := he 1
    have h₃ : x 3 = z 3 := he 2
    simp only [sides,box,cell,mem_inter_iff,after_eq,before_eq,mem_setOf,h₁,h₂,h₃,mem_univ]
  by_cases h : x ∈ cell (sides r c T a b)
  · rw [indicator_of_mem h,indicator_of_mem (hh.mp h),readout,readout,
      fixed_selection f c hD (he 0) (he 1) (he 2)]
    exact every_select (stored_all f c r (x := x) (y := z) (he 1)) z
  rw [indicator_of_not_mem h,indicator_of_not_mem (mt hh.mpr h)]

theorem stored_constant (hD : r.D = 0) :
    (report r f c v T a b).last = (report r f c v T a b).first := by
  rw [band_report,Rim.ledger,Control.ledger]
  dsimp only
  rw [Boost.slice_integral (spatial r f c) (show (upper 0 T).g = Control.plane 0 T from rfl)
    band_spatial,Boost.slice_integral (spatial r f c)
      (show (lower 0 0).g = Control.plane 0 0 from rfl) band_spatial]
  exact integral_congr_ae (Eventually.of_forall (same_slice f c hD T))

theorem total_export (hD : r.D = 0) (h : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    let m := report r f c v T a b
    m.exterior = m.work + m.front + m.drag + m.fluid + m.solid + m.slip ∧
    m.work < m.exterior := by
  intro m
  obtain ⟨_,_,hc,hf,hd,hl,hs,hv⟩ := band_balance f v h hT ht
  have hm : m.last = m.first := stored_constant f c v hD
  constructor <;> linarith only [hc.1,hm,hf,hd,hl,hs,hv]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.fixed_selection
#print axioms Kasumi.Impact.Atlas.Cylinder.stored_all
#print axioms Kasumi.Impact.Atlas.Cylinder.same_slice
#print axioms Kasumi.Impact.Atlas.Cylinder.stored_constant
#print axioms Kasumi.Impact.Atlas.Cylinder.total_export
