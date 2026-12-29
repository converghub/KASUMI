import ImpactCylinderRimDrag

/-! The thermal ledger's second channel equals the exact gain of the
scalar relaxation mode. All normalizations are determined by the physical
parameters and the chosen chamber. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control
def blockMass (a b : ℝ) := 2*(b-a)*(Rail.density r false + Rail.density r true)
def amplitude (a b : ℝ) := Real.sqrt (blockMass r a b) * r.d.W

variable {r c} {T a b : ℝ}

theorem block_positive (r : Rig) (h : a < b) : 0 < blockMass r a b :=
  mul_pos (mul_pos (by norm_num) (sub_pos.mpr h))
    (add_pos (Rail.density_pos _ _) (Rail.density_pos _ _))

theorem amplitude_positive (r : Rig) (h : a < b) : 0 < amplitude r a b :=
  mul_pos (Real.sqrt_pos.mpr (block_positive r h)) r.d.drift

theorem drag_mass (c : Arc) (hD : r.D = 0) (h : a < b) (hT : 0 < T) :
    (report r f c v T a b).drag =
      blockMass r a b * (r.d.W ^ 2 - Rail.drift r.d T ^ 2) := by
  rw [band_report]
  change Rim.heats r f c (Control.unit (slab 0 T (sides r c T a b))) 1 = _
  rw [Rim.heats_eq]
  change (∫ x, bulk (Rail.mesh r f) Coupled.drag x *
    Control.unit (slab 0 T (sides r c T a b)) x) = _
  simp only [drag_point f c hD]
  rw [four_coordinates,drag_time r hT,open_length a b h,open_length 0 2 (by norm_num),
    mean_mass,blockMass]
  ring

theorem block_square (r : Rig) (h : a < b) (s : ℝ) :
    Relax.decay (amplitude r a b) 0 s ^ 2 = blockMass r a b * Rail.drift r.d s ^ 2 := by
  rw [Relax.decay,amplitude,Rail.drift,zero_sub,mul_pow,mul_pow,
    Real.sq_sqrt (block_positive r h).le]
  ring

theorem drag_exact (c : Arc) (hD : r.D = 0) (h : a < b) (hT : 0 < T) :
    let u := amplitude r a b
    (report r f c v T a b).drag = u^2 - Relax.decay u 0 T^2 := by
  dsimp only
  rw [drag_mass f v c hD h hT,block_square r h,amplitude,mul_pow,Real.sq_sqrt
    (block_positive r h).le]
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.block_positive
#print axioms Kasumi.Impact.Atlas.Cylinder.amplitude_positive
#print axioms Kasumi.Impact.Atlas.Cylinder.drag_mass
#print axioms Kasumi.Impact.Atlas.Cylinder.block_square
#print axioms Kasumi.Impact.Atlas.Cylinder.drag_exact
