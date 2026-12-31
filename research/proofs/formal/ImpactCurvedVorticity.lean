import ImpactCurvedInverse

/-! Recovery from the one-sided traces of the measured image. The third
component of vorticity is a classical bulk value continued to each face.
The velocity jump is recorded separately from the two bulk derivatives. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (H : Sheet) (f g : Profile) (p : Params) (D : ℝ)

def sheetJump (s : Side) (z : ℝ) :=
  (Crossing.branch g p s D).v (crossing H D 0 z) 0 -
    (Crossing.branch f p s D).v (crossing H D 0 z) 0

theorem jump_formula (s : Side) (z : ℝ) :
    sheetJump H f g p D s z = s.a * (g.u (H.h z) - f.u (H.h z)) := by
  simp [sheetJump,Crossing.branch,Crossing.speed,Crossing.ν,crossing,mul_sub]

theorem slip_from_image (s : Side) (z : ℝ) :
    sheetJump H f g p D s z = s.a *
      ((plus H f g p (H.h z) z - minus H f g p (H.h z) z) / coeff p) := by
  rw [jump_formula]
  simp [minus,plus,←mul_sub,mul_div_cancel_left₀ _ (coeff_pos p).ne']

theorem incident_jump (z : ℝ) :
    sheetJump H f g p D (up p) z ≠ 0 ↔ f.u (H.h z) ≠ g.u (H.h z) := by
  rw [jump_formula]
  simp [show (up p).a = p.M from rfl,(zero_lt_one.trans p.incident).ne',sub_eq_zero,ne_comm]

theorem slip_ratio (z : ℝ) :
    sheetJump H f g p D (up p) z = (down p).m * sheetJump H f g p D (down p) z := by
  rw [jump_formula,jump_formula,←mul_assoc,Crossing.mass_coeff]
  rfl

theorem density_jump (s : Side) (x : X) :
    (Crossing.branch f p s D).ρ x ≠ (Crossing.branch g p s D).ρ x ↔
      f.u (x 2) ≠ g.u (x 2) := by
  change s.m / f.u (x 2)^2 ≠ s.m / g.u (x 2)^2 ↔ _
  apply not_congr
  rw [div_eq_div_iff (pow_pos (f.pos _) 2).ne' (pow_pos (g.pos _) 2).ne',
    mul_right_inj' s.density.ne']
  constructor
  · intro h
    nlinarith [f.pos (x 2),g.pos (x 2)]
  intro h
  rw [h]

theorem minus_deriv (y z : ℝ) (hy : y ≤ H.h z) :
    derivWithin (fun r => minus H f g p r z) (Iic y) y = coeff p * deriv f.u y := by
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Iic y y right_mem_Iic)
  apply (((f.smooth.differentiable (by norm_num) y).hasDerivAt.const_mul
    (coeff p)).hasDerivWithinAt).congr_of_mem _ right_mem_Iic
  intro r hr
  rw [minus,if_pos ((show r ≤ y from hr).trans hy)]

theorem plus_deriv (y z : ℝ) (hy : H.h z ≤ y) :
    derivWithin (fun r => plus H f g p r z) (Ici y) y = coeff p * deriv g.u y := by
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Ici y y left_mem_Ici)
  apply (((g.smooth.differentiable (by norm_num) y).hasDerivAt.const_mul
    (coeff p)).hasDerivWithinAt).congr_of_mem _ left_mem_Ici
  intro r hr
  rw [plus,if_neg (not_lt.mpr (hy.trans (show y ≤ r from hr)))]

theorem curl_from_image (s : Side) (x : X) :
    (x 2 ≤ H.h (x 3) → Crossing.curlZ (Crossing.branch f p s D) x =
      -s.a * (derivWithin (fun r => minus H f g p r (x 3)) (Iic (x 2)) (x 2) / coeff p)) ∧
    (H.h (x 3) ≤ x 2 → Crossing.curlZ (Crossing.branch g p s D) x =
      -s.a * (derivWithin (fun r => plus H f g p r (x 3)) (Ici (x 2)) (x 2) / coeff p)) := by
  constructor
  · intro h
    rw [minus_deriv _ _ _ _ _ _ h,mul_div_cancel_left₀ _ (coeff_pos p).ne',Crossing.curl_formula]
  intro h
  rw [plus_deriv _ _ _ _ _ _ h,mul_div_cancel_left₀ _ (coeff_pos p).ne',Crossing.curl_formula]

variable {H f g p D} {K : Sheet} {u v : Profile} {E : ℝ}

theorem recover_curl (h : SameData (mesh H f g p D) (mesh K u v p E))
    (s : Side) (x : X) (hs : H.h (x 3) = K.h (x 3)) :
    (x 2 ≤ H.h (x 3) → Crossing.curlZ (Crossing.branch f p s D) x =
      Crossing.curlZ (Crossing.branch u p s E) x) ∧
    (H.h (x 3) ≤ x 2 → Crossing.curlZ (Crossing.branch g p s D) x =
      Crossing.curlZ (Crossing.branch v p s E) x) := by
  have hl : (fun r => minus H f g p r (x 3)) = fun r => minus K u v p r (x 3) :=
    funext fun r => (traces_equal h r _).1
  have hr : (fun r => plus H f g p r (x 3)) = fun r => plus K u v p r (x 3) :=
    funext fun r => (traces_equal h r _).2
  constructor
  · intro hx
    rw [(curl_from_image H f g p D s x).1 hx,(curl_from_image K u v p E s x).1
      (hx.trans hs.le),hl]
  intro hx
  rw [(curl_from_image H f g p D s x).2 hx,(curl_from_image K u v p E s x).2
    (hs.ge.trans hx),hr]

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.jump_formula
#print axioms Kasumi.Impact.Atlas.Curved.slip_from_image
#print axioms Kasumi.Impact.Atlas.Curved.incident_jump
#print axioms Kasumi.Impact.Atlas.Curved.slip_ratio
#print axioms Kasumi.Impact.Atlas.Curved.density_jump
#print axioms Kasumi.Impact.Atlas.Curved.minus_deriv
#print axioms Kasumi.Impact.Atlas.Curved.plus_deriv
#print axioms Kasumi.Impact.Atlas.Curved.curl_from_image
#print axioms Kasumi.Impact.Atlas.Curved.recover_curl
