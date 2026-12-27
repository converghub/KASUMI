import FanSecants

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

open Buried (Train testSum)
open BuriedWeak (times Index site finish boundary ok)
open BuriedFV (lower_admits upper_admits)
variable {a : Range} {p q x t : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q)
  (ht : t ∈ times a)

include hp hq hle

theorem slope_tight :
    (p+3)*(q+3)*(compressed q-compressed p) ≤
      (3*p+1)*(3*q+1)*(upstream q-upstream p) := by
  have hv := Buried.positive hp
  have hw := Buried.positive hq
  have he : (3*p+1)*(3*q+1)*(upstream q-upstream p) -
      (p+3)*(q+3)*(compressed q-compressed p) = 4*(q-p)*(p-1)*(q-1) := by
    rw [(secant_id (strong hp) (strong hq)).1,(secant_id (strong hp) (strong hq)).2]
    unfold secU secC
    field_simp
    ring
  rw [←sub_nonneg,he]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle))
    (sub_nonneg.mpr (strong hp).le)) (sub_nonneg.mpr (strong hq).le)

theorem slope_point :
    (q+3)*(compressed q-compressed p) ≤ 2*(3*q+1)*(upstream q-upstream p) := by
  have hu := sub_nonneg.mpr (up_order hp hq hle)
  have h₁ := strong hp
  have h₂ := strong hq
  rcases le_total p 5 with h|h
  · apply le_of_mul_le_mul_left _ (show 0 < p+3 by linarith)
    rw [←mul_assoc]
    apply (slope_tight hp hq hle).trans
    have he := mul_le_mul_of_nonneg_right
      (show 3*p+1 ≤ 2*(p+3) by linarith) (mul_nonneg (show 0 ≤ 3*q+1 by linarith) hu)
    linarith only [he]
  apply (mul_le_mul_of_nonneg_left (slope_coarse hp hq hle)
    (show 0 ≤ q+3 by linarith)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hu

include ht
omit hp hle in
theorem core_tight : (3*q+1)*core a q t ≤ 3*(q+3)/32 := by
  have hs := Buried.high (strong hq)
  have hu : (1+speed q)*window a ≤ 1/32 := by
    rw [←Buried.horizon a]
    gcongr
    · exact (window_pos a).le
    exact Buried.fastest hq
  have hv : (1+speed q)*lag a t ≤ 3/64 := by
    unfold lag
    linarith only [hu,mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 1+speed q by positivity)]
  have he : (3*q+1)*core a q t = 2*(q+3)*((1+speed q)*lag a t) := by
    have hd := sub_pos.mpr (strong hq)
    unfold core speed
    field_simp
    ring
  rw [he]
  have h₁ := Buried.positive hq
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ q+3 by positivity)]

omit hp hle in
theorem core_short : core a q t ≤ 3/32 := by
  have hs := strong hq
  apply le_of_mul_le_mul_left _ (show 0 < 3*q+1 by linarith)
  linarith only [core_tight hq ht,hs]

theorem core_gap :
    (compressed q-compressed p)*core a q t ≤ 3/16*(upstream q-upstream p) := by
  have hs := Buried.positive hq
  have h₁ := (Buried.partition hq ht).1
  have h₂ := sub_nonneg.mpr (up_order hp hq hle)
  have he := mul_le_mul_of_nonneg_right (slope_point hp hq hle) h₁.le
  have hf := mul_le_mul_of_nonneg_right (core_tight hq ht) h₂
  apply le_of_mul_le_mul_left _ (show 0 < q+3 by positivity)
  linarith only [he,hf]

end Kasumi.Fan
#print axioms Kasumi.Fan.slope_tight
#print axioms Kasumi.Fan.slope_point
#print axioms Kasumi.Fan.core_tight
#print axioms Kasumi.Fan.core_short
#print axioms Kasumi.Fan.core_gap
