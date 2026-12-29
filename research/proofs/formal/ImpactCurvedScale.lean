import ImpactCurvedGauge

/-! At a fixed net thermal distribution and a fixed sheet, the incoming
shear and slip can be multiplied simultaneously by any positive number.
For gamma two the Mach number realizing that multiplier is unique. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

def gain (p : Params) := p.M / coeff p

theorem gain_pos (p : Params) : 0 < gain p :=
  div_pos (zero_lt_one.trans p.incident) (coeff_pos p)

theorem gain_two (p : Params) (h : p.γ = 2) :
    gain p = 9*p.M^2 / ((p.M^2-1)*(2*p.M^2+1)) := by
  have hm := zero_lt_one.trans p.incident
  have hs : 0 < p.M^2-1 := by nlinarith [p.incident]
  rw [gain,coeff_two p h]
  field_simp
  ring

theorem gain_injective {p q : Params} (hp : p.γ = 2) (hq : q.γ = 2)
    (h : gain p = gain q) : p.M = q.M := by
  have a := zero_lt_one.trans p.incident
  have b := zero_lt_one.trans q.incident
  have hs : 0 < p.M^2-1 := by nlinarith [p.incident]
  have ht : 0 < q.M^2-1 := by nlinarith [q.incident]
  rw [gain_two p hp,gain_two q hq,div_eq_div_iff (by positivity) (by positivity)] at h
  have e : (p.M^2-q.M^2)*(2*p.M^2*q.M^2+1) = 0 := by
    linear_combination -h / 9
  have r := (mul_eq_zero.mp e).resolve_right (by positivity)
  nlinarith

theorem gain_onto {a : ℝ} (ha : 0 < a) :
    ∃ q : Params, q.γ = 2 ∧ gain q = a := by
  let b := 3*a-9
  let r := Real.sqrt (b^2+72*a)
  let x := (r-b)/(4*a)
  have hr : r^2 = b^2+72*a := Real.sq_sqrt (by positivity)
  have hr' : b < r := by
    have h := Real.sqrt_nonneg (b^2+72*a)
    change 0 ≤ r at h
    nlinarith
  have hx : 0 < x := div_pos (sub_pos.mpr hr') (by positivity)
  have eq : 9*(x+1) = a*(x*(2*(x+1)+1)) := by
    unfold x
    field_simp
    unfold b at hr ⊢
    linear_combination (-8*a^2) * hr
  let M := Real.sqrt (x+1)
  have hM : 1 < M := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_left 1 hx)
  let q : Params := ⟨2,M,by norm_num,hM⟩
  refine ⟨q,rfl,?_⟩
  have he : q.M^2 = x+1 := Real.sq_sqrt (by positivity)
  rw [gain_two q rfl,he,add_sub_cancel_right,div_eq_iff (by positivity)]
  exact eq

variable (H : Sheet) (f g : Profile) (p q : Params) (D : ℝ)

theorem scale_identity {a : ℝ} (h : gain q = a * gain p) :
    q.M * (coeff p / coeff q) = a*p.M := by
  unfold gain at h
  calc
    _ = q.M / coeff q * coeff p := by ring
    _ = _ := by rw [h,mul_assoc,div_mul_cancel₀ _ (coeff_pos p).ne']

theorem scale_solution {a : ℝ} (ha : 0 < a) :
    ∃ r : Params, r.γ = 2 ∧
      SameData (mesh H f g p D) (mesh H (rescale f p r) (rescale g p r) r D) ∧
      (∀ z, sheetJump H (rescale f p r) (rescale g p r) r D (up r) z =
        a * sheetJump H f g p D (up p) z) ∧
      ∀ (u : Profile) (x : X), Crossing.curlZ (Crossing.branch (rescale u p r) r (up r) D) x =
        a * Crossing.curlZ (Crossing.branch u p (up p) D) x := by
  obtain ⟨r,hr,he⟩ := gain_onto (mul_pos ha (gain_pos p))
  have hm := scale_identity p r he
  refine ⟨r,hr,scaled_data H f g p r D,fun z => ?_,fun u x => ?_⟩
  · rw [jump_formula,jump_formula]
    simp only [rescale,up,←mul_sub,←mul_assoc,hm]
  have e : deriv (rescale u p r).u (x 2) = coeff p / coeff r * deriv u.u (x 2) :=
    (((u.smooth.differentiable (by norm_num) _).hasDerivAt).const_mul _).deriv
  rw [Crossing.curl_formula,Crossing.curl_formula,e]
  simp only [up,←mul_assoc,neg_mul,hm,mul_neg]

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.gain_pos
#print axioms Kasumi.Impact.Atlas.Curved.gain_two
#print axioms Kasumi.Impact.Atlas.Curved.gain_injective
#print axioms Kasumi.Impact.Atlas.Curved.gain_onto
#print axioms Kasumi.Impact.Atlas.Curved.scale_identity
#print axioms Kasumi.Impact.Atlas.Curved.scale_solution
