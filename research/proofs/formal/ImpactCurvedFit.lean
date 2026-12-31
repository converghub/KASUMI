import ImpactCurvedSensors

/-! Prescribe the incident vorticity at an arbitrary station while fitting
the original point samples and finitely many area integrals exactly.
The profile is perturbed multiplicatively to preserve positivity on the
whole real line, without a uniform lower bound on the original profile. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable {ι : Type} [Fintype ι]

theorem fit (f : Profile) (p : Params) (D : ℝ) (S : Finset ℝ)
    (ψ : ι → Scalar) (hn : ∀ i, Nice (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i))
    (y ω ε : ℝ) (he : 0 < ε) :
    ∃ u : Profile,
      (∀ x ∈ insert y S, u.u x = f.u x) ∧
      (∀ x, |u.u x - f.u x| < ε * f.u x) ∧
      (∀ x : X, x 2 = y → Crossing.curlZ (Crossing.branch u p (up p) D) x = ω) ∧
      ∀ i, area (shock D) (fun a => u.u (a 1)) (ψ i) =
        area (shock D) (fun a => f.u (a 1)) (ψ i) := by
  let W := fun i (a : Vec) => f.u (a 1) * ψ i (face (shock D) a)
  have hw (i : ι) : Integrable (W i) volume :=
    area_able (shock D) (l := fun a => f.u (a 1))
      (nice (f.smooth.continuous.comp (continuous_apply _))) (hn i) (hc i)
  let d := (ω / -p.M - deriv f.u y) / f.u y
  obtain ⟨v,hi,hv,hb⟩ := invisible_change (insert y S) W hw y d (min 1 ε) (lt_min one_pos he)
  have small (x : ℝ) := (norm_change _ v x).trans_lt hb
  have pos (x : ℝ) : 0 < 1+v.val x := by
    have h := (abs_lt.mp ((small x).trans_le (min_le_left _ _))).1
    linarith only [h]
  let u : Profile := ⟨fun x => f.u x * (1+v.val x),
    f.smooth.mul (contDiff_const.add v.property.1),fun x => mul_pos (f.pos x) (pos x)⟩
  have van : v.val y = 0 := v.property.2 _ (Finset.mem_insert_self _ _)
  refine ⟨u,fun x hx => ?_,fun x => ?_,fun x hx => ?_,fun i => ?_⟩
  · simp [u,v.property.2 x hx]
  · have e : u.u x - f.u x = v.val x * f.u x := by dsimp [u]; ring
    rw [e,abs_mul,abs_of_pos (f.pos x)]
    exact mul_lt_mul_of_pos_right ((small x).trans_le (min_le_right _ _)) (f.pos x)
  · have dd : deriv (fun r => v.val r) y = d := hv
    have du : deriv u.u y = ω / -p.M := by
      have e := ((f.smooth.differentiable (by norm_num) y).hasDerivAt.mul
        ((change_differentiable _ y v).hasDerivAt.const_add 1)).deriv
      simp only [van,dd,add_zero,mul_one,d,mul_div_cancel₀ _ (f.pos y).ne',add_sub_cancel] at e
      exact e
    rw [Crossing.curl_formula,hx,du,show (up p).a = p.M from rfl]
    exact mul_div_cancel₀ _ (neg_ne_zero.mpr (zero_lt_one.trans p.incident).ne')
  · have e (a : Vec) : u.u (a 1) * ψ i (face (shock D) a) =
        W i a + v.val (a 1) * W i a := by dsimp [u,W]; ring
    unfold area
    simp only [e]
    rw [integral_add (hw i) (sensor_able _ (hw i) v),hi i,add_zero]

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.fit
