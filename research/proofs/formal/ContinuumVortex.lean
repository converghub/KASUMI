import ContinuumPDE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A bounded, periodic shear in oblique coordinates. It depends on all
three Cartesian coordinates but is invariant along its own direction. -/
noncomputable section
namespace Kasumi.Continuum
open Finset Real SlipClock

theorem last3 {α : Type*} (x : α) (xs : Fin 2 → α) :
    Matrix.vecCons x xs (2 : Fin 3) = xs 1 := rfl
attribute [local simp] last3

def direction : X := ![1/3,2/3,2/3]

theorem direction_unit : unit direction := by
  norm_num [unit,direction,Fin.sum_univ_three,Matrix.cons_val]

def waveA (x : X) := 2*x 0 + x 1 - 2*x 2
def waveB (x : X) := 2*x 0 - 2*x 1 + x 2

def vortex (b : ℝ) (x : X) := b + sin (waveA x) + sin (waveB x)
def gradient (x : X) (a : D) : ℝ :=
  cos (waveA x) * ![2,1,-2] a + cos (waveB x) * ![2,-2,1] a

theorem vortex_cont (b : ℝ) : Continuous (vortex b) := by
  unfold vortex waveA waveB
  fun_prop

theorem gradient_cont (a : D) : Continuous (fun x => gradient x a) := by
  unfold gradient waveA waveB
  fun_prop

theorem shear (b : ℝ) : Shear direction (vortex b) gradient := by
  refine ⟨direction_unit,?_,?_⟩
  · intro x a
    have h (i : D) : HasDerivAt (fun r => Function.update x a r i)
        (if i=a then 1 else 0) (x a) := by
      by_cases hi : i=a
      · subst i; simpa using hasDerivAt_id' (x a)
      simpa [Function.update_of_ne hi,hi] using hasDerivAt_const (x a) (x i)
    have ha : HasDerivAt (fun r => waveA (Function.update x a r))
        (![2,1,-2] a) (x a) := by
      convert (((h 0).const_mul 2).add (h 1)).sub ((h 2).const_mul 2) using 1
      fin_cases a <;> norm_num [Fin.ext_iff,Matrix.cons_val]
    have hb : HasDerivAt (fun r => waveB (Function.update x a r))
        (![2,-2,1] a) (x a) := by
      convert (((h 0).const_mul 2).sub ((h 1).const_mul 2)).add (h 2) using 1
      fin_cases a <;> norm_num [Fin.ext_iff,Matrix.cons_val]
    simpa [vortex,gradient] using (ha.sin.const_add b).add hb.sin
  intro x
  norm_num [Fin.sum_univ_three,direction,gradient,Matrix.cons_val]
  ring

def curlZ (u : Field) (t : ℝ) (x : X) (i : D) :=
  deriv (fun a => (u t (Function.update x 0 a) i).v 1) (x 0) -
  deriv (fun a => (u t (Function.update x 1 a) i).v 0) (x 1)

theorem derivative_v {n : X} {B : X → ℝ} {G : X → X} (hs : Shear n B G)
    (g : Medium) (w : ℝ → ℝ) (t : ℝ) (x : X) (i a b : D) :
    deriv (fun z => (flow g n B w t (Function.update x b z) i).v a) (x b) = n a * G x b :=
  (((hs.line x b).add_const (side i*w t)).const_mul (n a)).deriv

theorem spin (g : Medium) (w : ℝ → ℝ) (b t : ℝ) (i : D) :
    curlZ (flow g direction (vortex b) w) t 0 i = 3 := by
  rw [curlZ,derivative_v (shear b),derivative_v (shear b)]
  norm_num [direction,gradient,waveA,waveB]

def sound (g : Medium) := √((g 0).γ * (((g 0).γ-1)*3))
def mach (g : Medium) (q : Q) :=
  √((∑ a, (q 0).v a ^ 2) * (q 0).ρ / ((g 0).γ * (q 0).p))

def solution (g : Medium) (M : ℝ) (w : ℝ → ℝ) :=
  flow g direction (vortex (M*sound g - 1)) w

theorem all_mach (g : Medium) {M : ℝ} (hM : 0 ≤ M) {w : ℝ → ℝ} (hw : w 0 = 1) :
    mach g (solution g M w 0 0) = M := by
  have hp : 0 < (g 0).γ * (((g 0).γ-1)*3) :=
    mul_pos (zero_lt_one.trans (g 0).exponent) (mul_pos (sub_pos.mpr (g 0).exponent) (by norm_num))
  have hs : sound g ^ 2 = (g 0).γ * (((g 0).γ-1)*3) := Real.sq_sqrt hp.le
  have hv (a : D) : (solution g M w 0 0 0).v a = direction a * (M*sound g) := by
    norm_num [solution,flow,packet,state,hw,side,vortex,waveA,waveB,Fin.ext_iff]
  have hr : (solution g M w 0 0 0).ρ = 1 := rfl
  have he : (solution g M w 0 0 0).p = ((g 0).γ-1)*3 := by
    norm_num [solution,flow,packet,state,hw,d_zero,thermal,keep,massOf,offset,Fin.ext_iff]
  simp only [mach,hv,norm_sq direction_unit,hr,mul_one,he]
  rw [mul_pow,hs,mul_div_cancel_right₀ _ hp.ne',Real.sqrt_sq hM]

end Kasumi.Continuum
#print axioms Kasumi.Continuum.last3
#print axioms Kasumi.Continuum.direction_unit
#print axioms Kasumi.Continuum.vortex_cont
#print axioms Kasumi.Continuum.gradient_cont
#print axioms Kasumi.Continuum.shear
#print axioms Kasumi.Continuum.derivative_v
#print axioms Kasumi.Continuum.spin
#print axioms Kasumi.Continuum.all_mach
