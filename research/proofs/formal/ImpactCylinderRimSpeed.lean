import ImpactCylinderRimMach

/-! Every positive laboratory Mach is compatible with any prescribed
transverse velocity. At zero laboratory Mach the transverse motion must
vanish for this gas datum. The no-motion endpoint is attained. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Crossing (gas up down)
variable {r f v} {M N a ε : ℝ}

theorem calibrated (c : Arc) (i : Bool) (t z ω : ℝ) (hM : 0 ≤ M) (hu : f.u (-1/2) = a)
    (hd : deriv f.u (-1/2) = -ω/r.p.M)
    (he : (r.p.M * a + r.D + v 0)^2 + (v 1)^2 + (v 2)^2 = M^2 * a^2) :
    readings r f c v i t z M r.p.M ω := by
  refine ⟨?_,normal_formula r f c v i t z,curl_formula r f c v i t z ω hd⟩
  have hp := f.pos (-1/2)
  rw [hu] at hp
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hM).mp
  change labSquare r f c v i t z = M^2
  rw [mach_formula,hu,he,mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]

theorem lab_zero (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i : Bool) (t z : ℝ) :
    labSquare r f c v i t z = 0 ↔
      r.p.M * f.u (-1/2) + r.D + v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  rw [mach_formula,div_eq_zero_iff]
  have hu := f.pos (-1/2)
  rw [or_iff_left (pow_ne_zero _ hu.ne')]
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)],
      by nlinarith [sq_nonneg (r.p.M * f.u (-1/2) + r.D + v 0),sq_nonneg (v 2)],
      by nlinarith [sq_nonneg (r.p.M * f.u (-1/2) + r.D + v 0),sq_nonneg (v 1)]⟩
  rintro ⟨h₁,h₂,h₃⟩
  rw [h₁,h₂,h₃]
  norm_num

theorem design (N : ℝ) (hM : 0 ≤ M) (y z : ℝ) (hc : M = 0 → y = 0 ∧ z = 0) :
    ∃ (u : ℝ) (v : Vec), 0 < u ∧ v 1 = y ∧ v 2 = z ∧
      (N*u + v 0)^2 + (v 1)^2 + (v 2)^2 = M^2 * u^2 := by
  by_cases h : y = 0 ∧ z = 0
  · refine ⟨1,![M-N,0,0],one_pos,h.1.symm,h.2.symm,?_⟩
    change (N*1+(M-N))^2 + 0^2 + 0^2 = M^2 * 1^2
    ring
  have hp : 0 < M := hM.lt_of_ne (Ne.symm (mt hc h))
  have he : 0 < y^2 + z^2 := by
    by_cases hy : y = 0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (fun hz => h ⟨hy,hz⟩))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _)
  let u := Real.sqrt (y^2+z^2) / M
  refine ⟨u,![-(N*u),y,z],div_pos (Real.sqrt_pos.mpr he) hp,rfl,rfl,?_⟩
  change (N*u + -(N*u))^2 + y^2 + z^2 = _
  rw [add_neg_cancel,zero_pow (by decide : 2 ≠ 0),zero_add]
  unfold u
  rw [div_pow,Real.sq_sqrt he.le,mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]

theorem realize (r : Rig) (c : Arc) (hD : r.D = 0) (hM : 0 ≤ M) (y z ω : ℝ)
    (hc : M = 0 → y = 0 ∧ z = 0) (S : Finset ℝ) (hε : 0 < ε) :
    ∃ (u : ℝ) (v : Vec) (f : Profile), 0 < u ∧ v 1 = y ∧ v 2 = z ∧
      (∀ x ∈ insert (-1/2) S, f.u x = u) ∧ (∀ x, |f.u x - u| < ε) ∧
      (∀ i t Z, readings r f c v i t Z M r.p.M ω) := by
  obtain ⟨u,V,hu,h₁,h₂,he⟩ := design r.p.M hM y z hc
  obtain ⟨g,hd,hv,hs⟩ := arbitrary_speed S (-ω/r.p.M) hu hε
  refine ⟨u,V,g,hu,h₁,h₂,hv,hs,fun i t Z =>
    calibrated c i t Z ω hM (hv _ (Finset.mem_insert_self _ _)) hd ?_⟩
  rwa [hD,add_zero]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.calibrated
#print axioms Kasumi.Impact.Atlas.Cylinder.lab_zero
#print axioms Kasumi.Impact.Atlas.Cylinder.design
#print axioms Kasumi.Impact.Atlas.Cylinder.realize
