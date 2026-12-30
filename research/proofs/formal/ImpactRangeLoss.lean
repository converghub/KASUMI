import ImpactRangeUniversal

/-! A pressure-offset-independent majorant. The shock heat is strictly less than half the pressure jump times the piston speed for one stream. The speed is bounded by the jump and density alone. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}

variable {r q : Rig} {c : Arc} {T a b M N ω ρ : ℝ} {v : Vec} {x : Channels}


theorem primitive_pos {u A B g : ℝ} (hu : 0 < u) (hp : 0 < A/g-B) (hg : 1 < g) :
    0 < Caloric.primitive A B g u := by
  have hd := sub_pos.mpr hg
  have he := Real.add_one_lt_exp (mul_pos hu hd).ne'
  have hi := Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
  have hj : u < (Real.exp (u*(g-1))-1)/(g-1) :=
    (lt_div_iff₀ hd).mpr (by linarith only [he])
  exact mul_pos hp (by linarith only [hi,hj])

theorem single (A : Fluid) {d : ℝ} (hd : 0 < d) :
    A.heat d < d * A.v d / 2 := by
  have hp : 0 < (A.K d-d/2)/A.g.γ-d/2 := by
    have hg := zero_lt_one.trans A.g.exponent
    have he : (A.K d-d/2)/A.g.γ-d/2 = A.P := by
      rw [Fluid.K,Fluid.A,Fluid.B]
      field_simp
      ring
    exact he.symm ▸ A.P_pos
  have ha := primitive_pos (Real.log_pos (A.r_gt hd)) hp A.g.exponent
  rw [Caloric.heat_split A hd.le]
  have hi := mul_pos (sub_pos.mpr (A.faster hd.le)) (mul_pos (A.r_pos hd.le) ha)
  have he := congrArg (fun z => d*z) (A.mass hd.le)
  dsimp only at he
  linarith only [he,hi]

theorem material_bound (r : Rig) :
    material r < r.o.d*r.o.piston := by
  have hh (j : Bool) : r.o.loss (r.material j).g.γ < r.o.d*r.o.piston/2 := by
    rw [←(r.fits j).heat,←(r.fits j).v]
    exact single _ r.o.rise
  rw [material]
  linarith only [hh false,hh true]

theorem decay (r : Rig) :
    material r * Real.sqrt r.o.ρ < r.o.d*Real.sqrt r.o.d := by
  have hρ := r.o.density
  have hd := r.o.rise
  have hz := Real.sqrt_pos.mpr hd
  have ha : r.o.piston * Real.sqrt r.o.ρ < Real.sqrt r.o.d := by
    rw [Shot.piston,Shot.Z,Real.sqrt_mul hρ.le,
      div_mul_eq_mul_div,div_lt_iff₀ (mul_pos (Real.sqrt_pos.mpr hρ) (Real.sqrt_pos.mpr r.o.K_pos))]
    have ht := mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hd.le r.o.d_lt) hz
    rw [←sq,Real.sq_sqrt hd.le] at ht
    linarith only [mul_lt_mul_of_pos_right ht (Real.sqrt_pos.mpr hρ)]
  exact (mul_lt_mul_of_pos_right (material_bound r) (Real.sqrt_pos.mpr hρ)).trans
    (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left ha hd)

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.primitive_pos
#print axioms Kasumi.Impact.Atlas.Realization.single
#print axioms Kasumi.Impact.Atlas.Realization.material_bound
#print axioms Kasumi.Impact.Atlas.Realization.decay
