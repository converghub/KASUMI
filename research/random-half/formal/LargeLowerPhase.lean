import LargeLowerMoment

/-! Complex tilts on an opposite pair. Its signed Fourier phase cancels before the triangle inequality. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Phase
open Real
variable {I : Type} [DecidableEq I] {σ : I → I} {i j : I}
    {f : I → ℂ} {g : I → ℝ}

def mix (x y : ℝ) : ℂ := x + y*Complex.I
def factor (z : ℂ) := Complex.exp z + Complex.exp (-z)

@[simp] theorem re_mix (x y : ℝ) : (mix x y).re = x := by simp [mix]
@[simp] theorem im_mix (x y : ℝ) : (mix x y).im = y := by simp [mix]
theorem mix_neg (x y : ℝ) : mix (-x) (-y) = -mix x y := by simp [mix]; ring

theorem length (x y : ℝ) :
    ‖factor (mix x y)‖^2 = 4*(1+sinh x^2-sin y^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,factor]
  simp only [Complex.add_re,Complex.add_im,Complex.exp_re,Complex.exp_im,
    Complex.neg_re,Complex.neg_im,re_mix,im_mix,cos_neg,sin_neg]
  have h1 : exp x*exp (-x)=1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have h2 := sin_sq_add_cos_sq y
  rw [sinh_eq]
  have h3 := congrArg (fun u => (exp x)^2*u) h2
  have h4 := congrArg (fun u => (exp (-x))^2*u) h2
  have h5 := congrArg (fun u => (cos y)^2*u) h1
  have h6 := congrArg (fun u => (sin y)^2*u) h1
  dsimp at h3 h4 h5 h6
  linarith only [h1,h2,h3,h4,h5,h6]

theorem contraction {x y z : ℝ} (he : sinh x^2 - sin y^2 ≤ sinh z^2) :
    ‖factor (mix x y)‖ ≤ exp z + exp (-z) := by
  apply le_of_sq_le_sq _ (by positivity)
  have hh : (exp z + exp (-z))^2 = 4 * (1+sinh z^2) := by
    rw [← cosh_sq z |>.trans (add_comm _ _),cosh_eq]
    ring
  rw [length,hh]
  linarith only [he]

def Z (U : Finset I) (k : ℕ) (f : I → ℂ) :=
  ∑ A ∈ powersetCard k U, Complex.exp (∑ i ∈ A, f i)

omit [DecidableEq I] in
theorem zero (U : Finset I) (f : I → ℂ) : Z U 0 f = 1 := by simp [Z]

theorem insert_one (U : Finset I) (hi : i ∉ U) (k : ℕ) (f : I → ℂ) :
    Z (insert i U) (k+1) f = Z U (k+1) f + Complex.exp (f i)*Z U k f := by
  rw [Z,sum_card_insert _ hi]
  simp only [Z,mul_sum]
  congr 1
  apply sum_congr rfl
  intro A hA
  have hn : i ∉ A := fun h => hi ((mem_powersetCard.mp hA).1 h)
  rw [sum_insert hn,Complex.exp_add]

theorem insert_two (U : Finset I) (hi : i ∉ U) (hj : j ∉ U) (hij : i ≠ j)
    (k : ℕ) (hf : f j = -f i) :
    Z (insert i (insert j U)) (k+2) f =
      Z U (k+2) f + Z U k f + factor (f i)*Z U (k+1) f := by
  rw [insert_one _ (by simp [hi,hij] : i ∉ insert j U),insert_one _ hj,insert_one _ hj,hf,
    mul_add (Complex.exp (f i)),← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,factor]
  ring

theorem level_one (U : Finset I) (hi : i ∉ U) (hj : j ∉ U) (hij : i ≠ j)
    (hf : f j = -f i) :
    Z (insert i (insert j U)) 1 f = Z U 1 f + factor (f i) := by
  rw [insert_one _ (by simp [hi,hij] : i ∉ insert j U) 0,insert_one _ hj,
    zero,zero,hf,factor]
  ring

end Phase

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Phase.contraction
#print axioms Kasumi.Grid.Large.Phase.insert_two
