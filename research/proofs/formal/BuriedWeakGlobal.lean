import BuriedWeakTransverse

/-! The formulas extend continuously to all time for the integrated quantities. The PDE and the branch inequalities remain restricted to the admissible observation interval. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

structure Global (w : Buried.Field) : Prop where
  rho : Continuous w.ρ
  slip : Continuous w.a
  norm : Continuous (Function.uncurry w.u)
  shear : Continuous (Function.uncurry w.v)
  grad : Continuous (Function.uncurry w.ux)

theorem continuous_thin : Continuous thin := by
  apply Continuous.inv₀
  · fun_prop
  intro t
  exact (lt_max_of_lt_left (by norm_num : (0:ℝ) < 1/2)).ne'

theorem continuous_amp : Continuous amp :=
  (continuous_const.sub (continuous_const.mul continuous_id)).sqrt

theorem continuous_coeff : Continuous coeff := by
  have hc : Continuous clip := by unfold clip; fun_prop
  apply Continuous.div continuous_const ((continuous_const.sub hc).mul hc)
  intro x
  have hl : 1/2 ≤ clip x := le_max_left _ _
  have hh : clip x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  exact (mul_pos (show 0 < 9-clip x by linarith) (show 0 < clip x by linarith)).ne'

theorem global_quiet {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (u c m : ℝ) :
    Global (quiet hρ hp u c m) := by
  constructor <;> simp only [quiet,Function.uncurry_def] <;> fun_prop

theorem global_ambient (r : ℝ) : Global (ambient r) := by
  exact ⟨continuous_thin,continuous_amp,(continuous_thin.comp continuous_fst).mul
    (continuous_snd.sub continuous_const),continuous_const,continuous_thin.comp continuous_fst⟩

theorem global_middle (h : Admits a p) (α : ℝ) : Global (middle h α) := global_quiet ..
theorem global_inlet (h : Admits a p) (α r : ℝ) : Global (inlet h α r) := global_quiet ..
theorem global_buffer (a : Range) (α r : ℝ) : Global (buffer a α r) := global_quiet ..

theorem cont_ux (hw : Global w) : Continuous (fun q : ℝ × ℝ => w.ux q.1 q.2) := hw.grad

theorem vary_core (a : Range) (p : ℝ) : Continuous (core a p) :=
  wall_cont (shock a p)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.continuous_thin
#print axioms Kasumi.BuriedWeak.continuous_amp
#print axioms Kasumi.BuriedWeak.continuous_coeff
#print axioms Kasumi.BuriedWeak.global_quiet
#print axioms Kasumi.BuriedWeak.global_ambient
#print axioms Kasumi.BuriedWeak.global_middle
#print axioms Kasumi.BuriedWeak.global_inlet
#print axioms Kasumi.BuriedWeak.global_buffer
#print axioms Kasumi.BuriedWeak.cont_ux
#print axioms Kasumi.BuriedWeak.vary_core
