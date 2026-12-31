import ImpactEnvelopeCone

/-! A cubic in specific volume and entropy whose Hessian has trace one. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Set
open scoped RealInnerProductSpace

def hessianExample (p : Plane) : ℝ :=
  let x := p 0 - 1
  let s := p 1
  5 - 2 * x + 2 * s + x ^ 2 / 6 + x ^ 3 / 18 + 9 / 20 * x * s + (2 - x) * s ^ 2 / 6

def hessianDx (x s : ℝ) := -2 + x / 3 + x ^ 2 / 6 + 9 / 20 * s - s ^ 2 / 6
def hessianDs (x s : ℝ) := 2 + 9 / 20 * x + (2 - x) * s / 3

def hessianForm (a b u w : ℝ) := a * u ^ 2 + 2 * b * u * w + (1 - a) * w ^ 2

theorem hessian_smooth : ContDiff ℝ (⊤ : ℕ∞) hessianExample := by
  have h (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => p i) :=
    (EuclideanSpace.proj i (𝕜 := ℝ)).contDiff
  unfold hessianExample
  simp only [div_eq_mul_inv]
  repeat' first
    | exact contDiff_const
    | exact h _
    | apply ContDiff.sub
    | apply ContDiff.add
    | apply ContDiff.pow
    | apply ContDiff.mul

theorem hessian_coordinate (z v : Plane) (r : ℝ) (i : Fin 2) :
    HasDerivAt (fun a => line z v a i) (v i) r :=
  (EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt r (line_deriv z v r)

theorem hessian_first (z v : Plane) (r : ℝ) :
    HasDerivAt (fun a => hessianExample (line z v a))
      (hessianDx (line z v r 0 - 1) (line z v r 1) * v 0 +
       hessianDs (line z v r 0 - 1) (line z v r 1) * v 1) r := by
  have hx := (hessian_coordinate z v r 0).sub_const 1
  have hs := hessian_coordinate z v r 1
  have hg := ((hx.const_mul 2).const_sub 5).add (hs.const_mul 2)
  have hk := (hg.add ((hx.pow 2).div_const 6)).add ((hx.pow 3).div_const 18)
  have hh := (hk.add ((hx.const_mul (9 / 20)).mul hs)).add
    (((hx.const_sub 2).mul (hs.pow 2)).div_const 6)
  convert hh using 1
  unfold hessianDx hessianDs
  ring

theorem hessian_gradient (p v : Plane) :
    fderiv ℝ hessianExample p v =
      hessianDx (p 0 - 1) (p 1) * v 0 + hessianDs (p 0 - 1) (p 1) * v 1 := by
  have h := hessian_first p v 0
  rw [line_zero] at h
  exact (variation (hessian_smooth.differentiable (by norm_num) p) v).unique h

theorem hessian_second (z v : Plane) (r : ℝ) :
    deriv (deriv (fun a => hessianExample (line z v a))) r =
      hessianForm (line z v r 0 / 3) (9 / 20 - line z v r 1 / 3) (v 0) (v 1) := by
  have hx := (hessian_coordinate z v r 0).sub_const 1
  have hs := hessian_coordinate z v r 1
  have hd := ((((hx.div_const 3).const_add (-2)).add ((hx.pow 2).div_const 6)).add
    (hs.const_mul (9 / 20))).sub ((hs.pow 2).div_const 6)
  have he := ((hx.const_mul (9 / 20)).const_add 2).add (((hx.const_sub 2).mul hs).div_const 3)
  have hh := (hd.mul_const (v 0)).add (he.mul_const (v 1))
  have h : deriv (fun a => hessianExample (line z v a)) =
      fun a => hessianDx (line z v a 0 - 1) (line z v a 1) * v 0 +
        hessianDs (line z v a 0 - 1) (line z v a 1) * v 1 :=
    funext fun a => (hessian_first z v a).deriv
  rw [h]
  unfold hessianDx hessianDs hessianForm
  rw [hh.deriv]
  ring

theorem hessian_form_above {a b c u w : ℝ} (ha : c < a)
    (hd : b ^ 2 < (a - c) * (1 - a - c)) (hv : 0 < u ^ 2 + w ^ 2) :
    c * (u ^ 2 + w ^ 2) < hessianForm a b u w := by
  by_cases h : w = 0
  · subst w
    simp [hessianForm] at hv ⊢
    exact mul_lt_mul_of_pos_right ha hv
  have hs := mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero h)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ha.le)
  unfold hessianForm
  linarith only [hs, sq_nonneg ((a - c) * u + b * w)]

theorem hessian_form_bounds {a b c : ℝ} (ha : c < a) (hc : c < 1 - a)
    (hd : b ^ 2 < (a - c) * (1 - a - c)) {v : Plane} (hv : v ≠ 0) :
    c * ‖v‖ ^ 2 < hessianForm a b (v 0) (v 1) ∧
      hessianForm a b (v 0) (v 1) < (1 - c) * ‖v‖ ^ 2 := by
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hv' : 0 < v 0 ^ 2 + v 1 ^ 2 := hn ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  rw [hn]
  refine ⟨hessian_form_above ha hd hv', ?_⟩
  have hh := hessian_form_above hc (b := -b) (by rw [neg_sq]; linarith) hv'
  unfold hessianForm at hh ⊢
  linarith only [hh]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.hessian_smooth
#print axioms Kasumi.Impact.Envelope.hessian_coordinate
#print axioms Kasumi.Impact.Envelope.hessian_first
#print axioms Kasumi.Impact.Envelope.hessian_gradient
#print axioms Kasumi.Impact.Envelope.hessian_second
#print axioms Kasumi.Impact.Envelope.hessian_form_above
#print axioms Kasumi.Impact.Envelope.hessian_form_bounds
