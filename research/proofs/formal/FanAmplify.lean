import FanTrace
import FanContact

/-! All three vorticity magnitudes increase strictly for a nonzero mass-coordinate shear. The local friction source has a positive trace on each side. Its jump ratio is exactly the pressure ratio. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def spin (D B z : ℝ) (w : Field) (t x : ℝ) (i : I) :=
  ∑ d, (ShearLift.curl (physical D B z w) t x i d)^2

theorem spin_form {w : Field} {x : ℝ} (l : Local w t x) (i : I) :
    spin D B z w t x i=(w.base.vx t x*thin t)^2+(s i*w.ax t x)^2 := by
  change (∑ d, (ShearLift.curl (patch D B z w) t x i d)^2)=_
  rw [curl D B z _ _ _ l]
  simp [Fin.sum_univ_three]

include h ht hr
theorem core_sign : 0 ≤ r*(r*core a p t) := by
  rw [←mul_assoc,←sq,hr,one_mul]
  exact (Buried.partition h ht).1.le

theorem amplify (ha : α ≠ 0) (i : I) :
    let x := r*core a p t
    let u := spin D B z (inlet h α r) t x i
    let v := spin D B z (middle h α r) t x i
    0 < u ∧ u < v := by
  dsimp only
  rw [spin_form D B z (inlet_local h ht α r hr _),
    spin_form D B z (middle_local h ht α r hr _ (core_sign h ht r hr))]
  simp only [inlet,middle,still,lift,Buried.inlet,Buried.middle,Buried.quiet,zero_div,mul_zero,
    zero_pow (by decide : 2≠0),add_zero,mul_pow]
  have h₁ := thin_pos t
  have h₂ := rho_pre (strong h)
  have h₃ := pow_lt_pow_left₀ (Buried.compression (strong h)) h₂.le (by decide : 2≠0)
  have he := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₃ (sq_pos_of_ne_zero ha))
    (sq_pos_of_pos h₁)
  refine ⟨by positivity,he.trans_le ?_⟩
  exact le_add_of_nonneg_right (by positivity)

theorem shock_drag :
    let x := r*core a p t
    let l := MovingPatch.drag (physical D B z (inlet h α r)) t x
    let q := MovingPatch.drag (physical D B z (middle h α r)) t x
    0 < l ∧ q=p*l ∧ l < q := by
  have h₁ := inlet_local h ht α r hr (r*core a p t)
  have h₂ := middle_local h ht α r hr _ (core_sign h ht r hr)
  dsimp only
  have hl := actual_drag_strict D B z _ _ _ (inlet_scale h ht α r) h₁
  refine ⟨hl,?_⟩
  suffices e : MovingPatch.drag (physical D B z (middle h α r)) t (r*core a p t) =
      p*MovingPatch.drag (physical D B z (inlet h α r)) t (r*core a p t) by
    rw [e]
    exact ⟨rfl,lt_mul_of_one_lt_left hl (strong h)⟩
  rw [actual_rate _ _ _ _ _ _ (middle_scale h ht α r) h₂,
    actual_rate _ _ _ _ _ _ (inlet_scale h ht α r) h₁]
  simp only [pressure,inlet,middle,still,lift,Buried.inlet,Buried.middle,Buried.quiet]
  ring

omit ht in
theorem drag_trace_jump :
    let x := r*core a p t
    let l := dragK (inlet h α r) t x
    let q := dragK (middle h α r) t x
    0 < l ∧ q=p*l ∧ l < q := by
  dsimp only
  have hp := dragK_pos (inlet h α r) t (r*core a p t)
  suffices e : dragK (middle h α r) t (r*core a p t) =
      p*dragK (inlet h α r) t (r*core a p t) by
    rw [e]
    exact ⟨hp,rfl,lt_mul_of_one_lt_left hp (strong h)⟩
  have hs : r*(r*core a p t)=core a p t := by rw [←mul_assoc,←sq,hr,one_mul]
  simp only [dragK,coeff,pressure,inlet,middle,still,lift,Buried.inlet,Buried.middle,
    Buried.quiet,hs,amplitude_match h]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.spin_form
#print axioms Kasumi.Fan.core_sign
#print axioms Kasumi.Fan.amplify
#print axioms Kasumi.Fan.shock_drag
#print axioms Kasumi.Fan.drag_trace_jump
