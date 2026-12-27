import FanWeak

/-! Pressure sensitivity of the measured material marker. The inlet secant increases in each argument. -/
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

def secU (p q : ℝ) := (2/3:ℝ)*(1-16/((3*p+1)*(3*q+1)))
def secC (p q : ℝ) := 2*(1-16/((p+3)*(q+3)))

theorem secant_id (h : 1 < p) (k : 1 < q) :
    upstream q-upstream p=(q-p)*secU p q ∧ compressed q-compressed p=(q-p)*secC p q := by
  have hh : 0 < p := by linarith
  have hk : 0 < q := by linarith
  unfold upstream compressed secU secC
  constructor <;> field_simp <;> ring

theorem secant_positive (h : 1 < p) (k : 1 < q) :
    0 < secU p q ∧ 0 < secC p q := by
  have ha : 0 < p := by linarith
  have hb : 0 < q := by linarith
  have he : 16 < (p+3)*(q+3) := by nlinarith only [h,k,mul_pos (sub_pos.mpr h) (sub_pos.mpr k)]
  have hf : 16 < (3*p+1)*(3*q+1) := by nlinarith only [h,k,he]
  unfold secU secC
  exact ⟨mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one (by positivity)).mpr hf)),
    mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one (by positivity)).mpr he))⟩

theorem secant_order {r s : ℝ} (h : 1 < p) (k : 1 < q) (h₁ : p ≤ r) (h₂ : q ≤ s) :
    secU p q ≤ secU r s := by
  have ha : 0 < p := by linarith
  have hb : 0 < q := by linarith
  unfold secU
  gcongr
  linarith

theorem upstream_strict : StrictMonoOn upstream (Ioi (1:ℝ)) := by
  intro p hp q hq he
  exact sub_pos.mp ((secant_id hp hq).1.symm ▸
    mul_pos (sub_pos.mpr he) (secant_positive hp hq).1)

theorem compressed_strict : StrictMonoOn compressed (Ioi (1:ℝ)) := by
  intro p hp q hq he
  exact sub_pos.mp ((secant_id hp hq).2.symm ▸
    mul_pos (sub_pos.mpr he) (secant_positive hp hq).2)

include hp hq hle
theorem up_order : upstream p ≤ upstream q :=
  upstream_strict.monotoneOn (strong hp) (strong hq) hle

theorem comp_order : compressed p ≤ compressed q :=
  compressed_strict.monotoneOn (strong hp) (strong hq) hle

theorem slope_coarse : compressed q-compressed p ≤ 3*(upstream q-upstream p) := by
  rw [(secant_id (strong hp) (strong hq)).1,(secant_id (strong hp) (strong hq)).2,
    mul_left_comm 3]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hle)
  have h₁ := strong hp
  have h₂ := strong hq
  have hv : (p+3)*(q+3) ≤ (3*p+1)*(3*q+1) := by gcongr ?_ * ?_ <;> linarith
  have hw := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 16)
    (mul_pos (show 0 < p+3 by linarith) (by linarith)) hv
  unfold secC secU
  linarith only [hw]

end Kasumi.Fan
#print axioms Kasumi.Fan.secant_id
#print axioms Kasumi.Fan.secant_positive
#print axioms Kasumi.Fan.secant_order
#print axioms Kasumi.Fan.upstream_strict
#print axioms Kasumi.Fan.compressed_strict
#print axioms Kasumi.Fan.up_order
#print axioms Kasumi.Fan.comp_order
#print axioms Kasumi.Fan.slope_coarse
