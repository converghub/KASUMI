import FanCollision

/-! Shock and spatial error respond to pressure perturbations with two distinct secants. Their separation yields a nonzero quantitative lower bound for a scalar bottleneck. -/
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

open BuriedFV (share_range split_secant shockHeat)
variable {a : Range} {v w : Channels} (hv : separated a v) (hw : separated a w)

def shift (v w : Channels) := w.1-v.1+(w.2-v.2)
def shockShift (v w : Channels) := rate w.1-rate v.1+(rate w.2-rate v.2)

include hv hw
theorem secants :
    separation a ≤ BuriedFV.share v.1 w.1-BuriedFV.share v.2 w.2 := by
  have hp := strong (a:=a) (p:=v.1) (contained hv).1
  have hq := strong (a:=a) (p:=w.1) (contained hw).1
  have hj := strong (a:=a) (p:=v.2) (contained hv).2
  have hk := strong (a:=a) (p:=w.2) (contained hw).2
  unfold separation BuriedFV.share
  refine sub_le_sub ?_ ?_
  · apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith only [hp])
      (by linarith only [hq]))
    rw [sq]
    exact mul_le_mul (add_le_add_right hv.1.2 3) (add_le_add_right hw.1.2 3)
      (by linarith only [hq]) (by linarith only [hp,hv.1.2])
  have ht : 0 < a.hi-stepWidth a+3 := by
    unfold stepWidth
    linarith only [a.strong,a.valid]
  apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht)
  rw [sq]
  exact mul_le_mul (add_le_add_right hv.2.1 3) (add_le_add_right hw.2.1 3)
    ht.le (by linarith only [hj])

theorem separated_functional
    (he : w.1-v.1=stepWidth a ∨ v.2-w.2=stepWidth a) :
    ∃ c ∈ Icc (0:ℝ) 1,
      shockShift v w-c*shift v w=
      -(BuriedFV.share v.1 w.1-BuriedFV.share v.2 w.2)*stepWidth a := by
  have hp : Admits a v.1 := (contained hv).1
  have hq : Admits a w.1 := (contained hw).1
  have hj : Admits a v.2 := (contained hv).2
  have hk : Admits a w.2 := (contained hw).2
  have h₁ := (split_secant hp hq 1).1
  have h₂ := (split_secant hj hk 1).1
  unfold shockHeat BuriedFV.actual at h₁ h₂
  unfold shockShift shift
  rcases he with he|he
  · obtain ⟨h₃,h₄⟩ := share_range hj hk
    exact ⟨1-BuriedFV.share v.2 w.2,⟨by linarith only [h₄],by linarith only [h₃]⟩,by
      linear_combination h₁/4+h₂/4-(BuriedFV.share v.1 w.1-BuriedFV.share v.2 w.2)*he⟩
  obtain ⟨h₃,h₄⟩ := share_range hp hq
  exact ⟨1-BuriedFV.share v.1 w.1,⟨by linarith only [h₄],by linarith only [h₃]⟩,by
    linear_combination h₁/4+h₂/4-(BuriedFV.share v.1 w.1-BuriedFV.share v.2 w.2)*he⟩

theorem scalar_floor {t K : ℝ} {n : ℕ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (he : w.1-v.1=stepWidth a ∨ v.2-w.2=stepWidth a)
    (hS : -2*K ≤ 4*t*n*shockShift v w)
    (hX : -2*K ≤ -(4*t*n)*shift v w) :
    singleFloor a n t ≤ K := by
  obtain ⟨c,⟨hc,hu⟩,hh⟩ := separated_functional hv hw he
  have hd : 0 ≤ stepWidth a := div_nonneg (sub_nonneg.mpr a.valid) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left (secants hv hw)
    (show 0 ≤ t*n*stepWidth a by positivity)
  unfold singleFloor
  linarith only [hm,hS,mul_le_mul_of_nonneg_left hX hc,mul_le_mul_of_nonneg_right hu hK,
    congrArg (fun r => 4*t*n*r) hh]

end Kasumi.Fan
#print axioms Kasumi.Fan.secants
#print axioms Kasumi.Fan.separated_functional
#print axioms Kasumi.Fan.scalar_floor
