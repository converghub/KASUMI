import HiddenDrag
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact full-time common velocity. The coefficient scale is chosen so
that the slip decay rate is sum m. Time is nondimensionalized. -/
noncomputable section
namespace Kasumi.DecayMode
open Finset PhaseAffine PhaseDrag HiddenDrag Real

def G (d t : ℝ) := exp (-d*t)
def J (d t : ℝ) := (1-G d t)/d

theorem gpos (d t : ℝ) : 0 < G d t := exp_pos _
theorem gdiff (d t : ℝ) : HasDerivAt (G d) (-d*G d t) t := by
  unfold G
  simpa only [mul_one,mul_comm] using ((hasDerivAt_id' t).const_mul (-d)).exp

variable {d t : ℝ}

theorem jdiff (hd : 0 < d) (t : ℝ) : HasDerivAt (J d) (G d t) t := by
  convert ((hasDerivAt_const t 1).sub (gdiff d t)).div_const d using 1
  field_simp

theorem weights (hd : 0 < d) (ht : 0 ≤ t) :
    0 ≤ 1-G d t ∧ 0 ≤ J d t-t*G d t := by
  refine ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hd.le) ht)),?_⟩
  have hp := exp_pos (-d*t)
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (d*t)) hp.le
  rw [←exp_add,neg_mul,add_neg_cancel,exp_zero] at h
  rw [sub_nonneg,J,le_div_iff₀ hd]
  unfold G
  rw [neg_mul]
  linarith only [h]

theorem mode_squared (d t : ℝ) : (G d t)^2 = G (2*d) t := by
  rw [G,G,pow_two,←exp_add]
  congr 1
  ring

variable {I A : Type*} [Fintype I] [Fintype A]

def mass (m : I → ℝ) := ∑ i, m i
def flow (m : I → ℝ) (v : I → A → ℝ) (t : ℝ) (i : I) (a : A) :=
  G (mass m) t * v i a + J (mass m) t * dot m (fun j => v j a)

theorem total_pos [Nonempty I] {m : I → ℝ} (hm : ∀ i, 0 < m i) :
    0 < mass m := sum_pos (fun i _ => hm i) univ_nonempty

variable (m : I → ℝ) (v : I → A → ℝ) (k : I → I → ℝ)

omit [Fintype A] in
theorem initial : flow m v 0 = v := by
  funext i a
  simp [flow,J,G]

omit [Fintype A] in
theorem proportional (t : ℝ) (i : I) (a : A) :
    force (flow m v t) k i a = G (mass m) t * force v k i a := by
  unfold force lap
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold flow
  ring

theorem square (t : ℝ) (i : I) :
    heat (flow m v t) k i = G (2*mass m) t * heat v k i := by
  have hx (j : I) : dist2 (flow m v t) i j = G (2*mass m) t * dist2 v i j := by
    unfold dist2
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [←mode_squared]
    unfold flow
    ring
  unfold heat
  rw [←mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [hx]
  ring

theorem law (i : I) (x : I → ℝ) :
    lap (standard m) x i = m i * (mass m*x i-dot m x) := by
  unfold lap standard mass dot
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

variable {m v k}
omit [Fintype A] in
theorem exact_velocity [Nonempty I] (hm : ∀ i, 0 < m i) (hk : Visible v m k)
    (t : ℝ) (i : I) (a : A) :
    HasDerivAt (fun s => flow m v s i a) (-force (flow m v t) k i a / m i) t := by
  have hv := ((gdiff (mass m) t).mul_const (v i a)).add
    ((jdiff (total_pos hm) t).mul_const (dot m (fun j => v j a)))
  convert hv using 1
  rw [proportional,hk.2.2,force,law]
  have hh := hm i
  field_simp
  ring

omit [Fintype A] in
theorem same_forces (hk : Visible v m k) (t : ℝ) :
    force (flow m v t) k = force (flow m v t) (standard m) := by
  funext i a
  rw [proportional,proportional,hk.2.2]

end Kasumi.DecayMode
#print axioms Kasumi.DecayMode.gpos
#print axioms Kasumi.DecayMode.gdiff
#print axioms Kasumi.DecayMode.jdiff
#print axioms Kasumi.DecayMode.weights
#print axioms Kasumi.DecayMode.mode_squared
#print axioms Kasumi.DecayMode.total_pos
#print axioms Kasumi.DecayMode.initial
#print axioms Kasumi.DecayMode.proportional
#print axioms Kasumi.DecayMode.square
#print axioms Kasumi.DecayMode.law
#print axioms Kasumi.DecayMode.exact_velocity
#print axioms Kasumi.DecayMode.same_forces
