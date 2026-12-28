import BridgeModel
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Finset

theorem duration_pos {A : ℝ} (ha : 0 < A) : 0 < duration A := by
  unfold duration
  positivity

theorem window {T A c t : ℝ} (lo : 1/2 ≤ T) (hi : T ≤ A) (hc : c ≤ 1)
    (ht : 0 ≤ t) (hu : t ≤ duration A) : Bracket T A (d t) (slip c t) := by
  have ha : 0 < A := by linarith
  have hd := d_pos t
  have h1 := d_le t ht
  have h2 : 1-d t ≤ t := by unfold d; linarith [Real.add_one_le_exp (-t)]
  have hw := slip_pos c t
  have hm := (slip_le c t).trans h1
  have h3 : 1-slip c t ≤ 2*t := by
    have hl := le_max_right (c-d t) (0:ℝ)
    have hu' : max (c-d t) 0 ≤ 1-d t := max_le (by linarith) (by linarith)
    have hb : max (c-d t) 0 ^2 ≤ t := by nlinarith
    have hz : slip c t * (1+max (c-d t) 0^2) = d t :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (max (c-d t) 0))]
  have h4 : t * (A+2) ≤ 1/8 := by
    unfold duration at hu
    rw [le_div_iff₀ (by positivity)] at hu
    linarith
  refine ⟨ha,hw,?_,?_,?_⟩
  · unfold cold
    nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]
  · unfold cold
    nlinarith [mul_le_mul_of_nonneg_left h2 ha.le,sq_nonneg (1-slip c t)]
  unfold hot
  nlinarith [mul_pos ha hd]

def thermalPair (σ A z w : ℝ) := A+1/4+(1-w^2)/2+σ*(A*z)

def member (g : StiffPhase.EOS) (σ A : ℝ) (w : ℝ → ℝ) (t : ℝ) (_ : X) :=
  state g 0 tangent (thermalPair σ A (d t) (w t)) (σ*w t)

def pairJet (g : StiffPhase.EOS) (σ A z w : ℝ) : Slot → Rates D
  | none => temporalRate 0 tangent (σ*w)
    (gain z w*w^2-σ*(A*z)) (σ*(-gain z w*w))
  | some b => spaceRate g 0 tangent (thermalPair σ A z w) (σ*w) b 0

theorem pair_rate (σ A c t : ℝ) :
    HasDerivAt (fun v => thermalPair σ A (d v) (slip c v))
      (gain (d t) (slip c t)*slip c t^2-σ*(A*d t)) t := by
  have h := (((((slip_rate c t).pow 2).const_sub 1).div_const 2).const_add (A+1/4)).add
    (((d_rate t).const_mul A).const_mul σ)
  convert h using 1
  norm_num
  ring

theorem member_solves (g : StiffPhase.EOS) (σ A c t : ℝ) (x : X) (hσ : σ^2 = 1)
    (hp : 0 < thermalPair σ A (d t) (slip c t)) :
    Single g (member g σ A (slip c)) t x
      (fun a => -(σ*(tangent a*(gain (d t) (slip c t)*slip c t)))) (-(σ*(A*d t)))
      (pairJet g σ A (d t) (slip c t)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro (_|b)
    · exact time_line tangent_unit g 0 (pair_rate σ A c t)
        ((slip_rate c t).const_mul σ) hp
    exact space_line tangent_unit g 0 b _ (hasDerivAt_const (x b) (σ*slip c t))
  · rintro (_|b)
    · exact ⟨differentiableAt_const _,((keep_rate (pair_rate σ A c t) hp).const_mul
        ((g.γ-1)*massOf 0)).differentiableAt⟩
    exact ⟨differentiableAt_const _,differentiableAt_const _⟩
  · simp [Fintype.sum_option,pairJet,temporalRate,spaceRate]
  · intro a
    simp [Fintype.sum_option,pairJet,temporalRate,spaceRate,show massOf 0 = 1 from rfl]
    ring
  simp [Fintype.sum_option,pairJet,temporalRate,spaceRate,show massOf 0 = 1 from rfl]
  linear_combination -(gain (d t) (slip c t)*slip c t^2)*hσ

end Kasumi.Bridge
#print axioms Kasumi.Bridge.duration_pos
#print axioms Kasumi.Bridge.window
#print axioms Kasumi.Bridge.pair_rate
#print axioms Kasumi.Bridge.member_solves
