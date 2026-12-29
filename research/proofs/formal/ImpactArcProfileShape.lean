import ImpactStableMach

/-! A rational transverse profile with a prescribed centre derivative. Its exact
oscillation on the full real line never exceeds half the chosen tolerance. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

structure Shape where
  s : ℝ
  ε : ℝ
  pos : 0 < ε
  small : ε < 1

variable (p : Shape) (x : ℝ)

def K := (1 + p.s^2) / (2 * p.ε)
def amplitude := |p.s| / (2*K p)
def den := 1 + K p ^ 2 * x^2
def branch := 1 - p.s*x / den p x
def sound := branch p (x + 1/2)

theorem K_pos : 0 < K p := by
  have := p.pos
  unfold K
  positivity

theorem den_pos : 0 < den p x := by
  unfold den
  positivity

theorem amplitude_le : amplitude p ≤ p.ε/2 := by
  apply (div_le_iff₀ (mul_pos (by norm_num) (K_pos p))).mpr
  have e : p.ε/2 * (2*K p) = (1 + p.s^2)/2 := by
    unfold K
    field_simp [p.pos.ne']
    ring
  rw [e]
  nlinarith [sq_nonneg (|p.s|-1),sq_abs p.s]

theorem strict_bound : |p.s| < 2*K p := by
  have h : amplitude p < 1 := (amplitude_le p).trans_lt (by linarith [p.small])
  exact (div_lt_one (mul_pos (by norm_num) (K_pos p))).mp h

theorem discriminant : 0 < 4*K p^2 - p.s^2 := by
  have hl := strict_bound p
  rw [abs_lt] at hl
  nlinarith only [sq_lt_sq' hl.1 hl.2]

theorem full_bound : |branch p x - 1| ≤ amplitude p := by
  have hk := K_pos p
  have hd := den_pos p x
  rw [branch,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_of_pos hd,abs_mul,amplitude]
  apply (div_le_div_iff₀ hd (by positivity)).mpr
  have h : |x| * (2*K p) ≤ den p x := by
    unfold den
    nlinarith only [sq_nonneg (K p * |x| - 1), congrArg ((K p)^2 * ·) (sq_abs x)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem sharp : |branch p (K p)⁻¹ - 1| = amplitude p := by
  have hk := K_pos p
  rw [branch,den,sub_right_comm,sub_self,zero_sub,abs_neg,inv_pow,mul_inv_cancel₀
    (by positivity),abs_div,abs_mul,abs_inv,abs_of_pos hk,abs_of_pos (by norm_num : (0:ℝ) < 1+1),
    amplitude]
  rw [show (1:ℝ)+1 = 2 by norm_num,←div_eq_mul_inv,div_div,mul_comm (K p)]

theorem close : |sound p x - 1| < p.ε :=
  ((full_bound p _).trans (amplitude_le p)).trans_lt (half_lt_self p.pos)

theorem branch_lower : 0 < 1-amplitude p ∧ 1-amplitude p ≤ branch p x := by
  constructor
  · linarith [amplitude_le p,p.small]
  · linarith [(abs_le.mp (full_bound p x)).1]

theorem branch_pos : 0 < branch p x := (branch_lower p x).1.trans_le (branch_lower p x).2

theorem sound_pos : 0 < sound p x := branch_pos p _

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.K_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.den_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.amplitude_le
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.strict_bound
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.discriminant
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.full_bound
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.sharp
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.close
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.branch_lower
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.branch_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.sound_pos
