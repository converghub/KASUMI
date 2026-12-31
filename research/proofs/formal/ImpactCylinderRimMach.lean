import ImpactCylinderRimTrace
import ImpactCylinderRimProfile

/-! The incoming laboratory Mach depends on the transverse speed. The normal
Mach relative to the shock and the jump in curl are frame invariant. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Crossing (gas up down)

def readings (t z M N ω : ℝ) :=
  let e := waveFace r f c v t z
  let x := point e
  let b := e.l.phase i
  let d := e.r.phase i
  Boost.laboratoryMach (gas r.p) b x = M ∧
  Boost.normalMach (gas r.p) b x Crossing.ν (r.D + v 0) = N ∧
  Crossing.curlZ b x = ω ∧ Crossing.curlZ d x = ω/(down r.p).m ∧
  (ω ≠ 0 → |Crossing.curlZ d x| < |Crossing.curlZ b x|)

def labSquare (t z : ℝ) :=
  let e := waveFace r f c v t z
  let b := e.l.phase i
  (Boost.laboratoryMach (gas r.p) b (point e))^2

theorem mach_formula (t z : ℝ) :
    let a := f.u (-1/2)
    labSquare r f c v i t z =
      ((r.p.M * a + r.D + v 0)^2 + (v 1)^2 + (v 2)^2) / a^2 := by
  dsimp only [labSquare]
  rw [(wave_traces r f c v i t z).1,wave_point]
  simp only [Boost.laboratoryMach,Boost.body,wavePoint,Function.comp_apply,Boost.pull_neg,
    Crossing.branch,Crossing.speed,Crossing.density,gas,up,Pi.add_apply]
  have hp := zero_lt_one.trans r.p.exponent
  rw [add_zero,mul_one_div_cancel hp.ne',div_one]
  have h : (![t,r.D*t,-1/2,z] : X) 2 = -1/2 := rfl
  rw [h,Real.sq_sqrt (mul_nonneg (one_div_nonneg.mpr (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  simp [Fin.sum_univ_three,Crossing.ν,one_div,div_eq_mul_inv]
  ring

theorem normal_formula (t z : ℝ) :
    let e := waveFace r f c v t z
    Boost.normalMach (gas r.p) (e.l.phase i) (point e) Crossing.ν (r.D + v 0) = r.p.M := by
  dsimp only
  have he : dot Crossing.ν v = v 0 := by simp [dot,Crossing.ν,Fin.sum_univ_three]
  rw [← he,(wave_traces r f c v i t z).1,wave_point,Boost.normal_mach,wavePoint,Boost.pull_neg]
  have hp := zero_lt_one.trans r.p.exponent
  have hn := zero_lt_one.trans r.p.incident
  have hu := f.pos (-1/2)
  have hs (a : ℝ) : dot Crossing.ν (fun j => a * Crossing.ν j) = a := by
    simp [dot,Crossing.ν,Fin.sum_univ_three]
  simp only [Boost.normalMach,Crossing.branch,Crossing.speed,Crossing.density,up,gas,hs,
    add_sub_cancel_right,add_zero,mul_one_div_cancel hp.ne',div_one]
  rw [show (![t,r.D*t,-1/2,z] : X) 2 = -1/2 from rfl,
    mul_pow,mul_comm (r.p.M^2),←mul_assoc,one_div,inv_mul_cancel₀ (pow_ne_zero 2 hu.ne'),
    one_mul,Real.sqrt_sq hn.le]

theorem curl_formula (t z ω : ℝ) (h : deriv f.u (-1/2) = -ω/r.p.M) :
    let e := waveFace r f c v t z
    let x := point e
    Crossing.curlZ (e.l.phase i) x = ω ∧
      Crossing.curlZ (e.r.phase i) x = ω/(down r.p).m ∧
      (ω ≠ 0 → |Crossing.curlZ (e.r.phase i) x| < |Crossing.curlZ (e.l.phase i) x|) := by
  dsimp only
  rw [(wave_traces r f c v i t z).1,(wave_traces r f c v i t z).2,wave_point]
  have he (b : Body) : Crossing.curlZ (Boost.body v b) (wavePoint r v t z) =
      Crossing.curlZ b ![t,r.D*t,-1/2,z] := by
    simp only [Crossing.curlZ,wavePoint,Boost.grad_body,Boost.pull_neg]
  rw [he,he]
  let x : X := ![t,r.D*t,-1/2,z]
  have hn := zero_lt_one.trans r.p.incident
  have hx : Crossing.curlZ (Crossing.branch f r.p (up r.p) r.D) x = ω := by
    rw [Crossing.curl_formula]
    change -r.p.M * deriv f.u (-1/2) = _
    rw [h,neg_div,neg_mul_neg,mul_div_cancel₀ _ hn.ne']
  refine ⟨hx,?_,fun hw => Crossing.strict_vorticity f r.p r.D x ?_⟩
  · rw [eq_div_iff (down r.p).density.ne',mul_comm,←hx]
    exact (Crossing.vorticity f r.p r.D x).symm
  change deriv f.u (-1/2) ≠ 0
  rw [h]
  exact div_ne_zero (neg_ne_zero.mpr hw) hn.ne'

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.mach_formula
#print axioms Kasumi.Impact.Atlas.Cylinder.normal_formula
#print axioms Kasumi.Impact.Atlas.Cylinder.curl_formula
