import CaseForceInput
noncomputable section
namespace Kasumi.CaseForce
open Kasumi.PressureWork Kasumi.WallLedger

variable {V E : Type*} [Fintype V] [Fintype E] (c : Input V E) (hw : valid c)

def exact := target (model c hw) (vec (pred c)) (vec c.h)
def before := dot E (vec c.l) (vec c.v - exact c hw)
def after := dot E (vec c.l) (vec c.u + vec c.change - exact c hw)

theorem offset_Z : after c hw = before c hw + (installed c : ℝ) := by
  rw [after,transfer_value,before,installed,←polar_Z,diff_rule,transfer]

theorem center_real :
    dot E (vec c.l) (vec c.v-vec (pred c)) + dot V (vec c.z) (B (model c hw) (vec c.h)) =
      (centerZ c : ℝ) := by
  have h : vec (c.v-pred c) = vec c.v - vec (pred c) := by
    ext i
    simp [vec]
  have e : G (model c hw) (vec c.z) = vec (difference c c.z) := by
    ext i
    simp [grad,model,difference,vec]
  rw [green,e,centerZ,Int.cast_add,←polar_Z,←polar_Z,h]

def crossing := 0 < centerZ c ∧ centerZ c+installed c<0 ∧
    radiusZ c < (centerZ c)^2 ∧ radiusZ c < (centerZ c+installed c)^2

variable [DecidableEq V]

theorem force_window (h : checks c) : (before c hw - (centerZ c:ℝ))^2 ≤ (radiusZ c:ℝ) := by
  let g := model c hw
  have hh := linear_read g (vec (pred c)) (vec c.h) (vec c.v) (vec c.l) (vec c.m)
    (vec c.z) (dual_load c hw h)
  simp only [consistent,linear,center_real] at hh
  have cap : sqN (R g) (Q g (vec c.h)) ≤ (gram c.h c.h:ℝ) := by
    apply le_trans _ (integer_cap c hw c.h)
    rw [orthogonal g (vec c.h)]
    exact le_add_of_nonneg_left (sq_nonnegative _ (R_nn g))
  rw [before,exact,hh,←center_real c hw,add_sub_cancel_left,radiusZ,Int.cast_mul]
  exact (cs _ _ _ (R_nn g)).trans (mul_le_mul cap (integer_cap c hw c.m)
    (sq_nonnegative _ (R_nn g)) ((sq_nonnegative _ (R_nn g)).trans cap))

theorem flip (h : checks c) (hf : crossing c) :
    0 < before c hw ∧ after c hw < 0 := by
  have h₁ : (0:ℝ) < (centerZ c:ℝ) := by exact_mod_cast hf.1
  have h₂ : (centerZ c:ℝ) + installed c < 0 := by exact_mod_cast hf.2.1
  have h₃ : (radiusZ c:ℝ) < (centerZ c:ℝ)^2 := by exact_mod_cast hf.2.2.1
  have h₄ : (radiusZ c:ℝ) < ((centerZ c:ℝ)+installed c)^2 := by exact_mod_cast hf.2.2.2
  have hu := force_window c hw h
  have hl : (centerZ c:ℝ) - before c hw < (centerZ c:ℝ) := by
    by_contra! bad
    have bad' := pow_le_pow_left₀ h₁.le bad 2
    rw [←neg_sub,neg_sq] at bad'
    linarith only [bad',hu,h₃]
  have hh : before c hw - (centerZ c:ℝ) < -((centerZ c:ℝ) + installed c) := by
    by_contra! bad
    have bad' := pow_le_pow_left₀ (neg_nonneg.mpr h₂.le) bad 2
    rw [neg_sq] at bad'
    linarith only [bad',hu,h₄]
  rw [offset_Z]
  constructor <;> linarith only [hl,hh]

theorem certified (h : checks c) (hf : crossing c) :
    B (model c hw) (exact c hw) = vec c.b ∧
    (∀ f, B (model c hw) f=vec c.b →
      (sqN (R (model c hw)) (vec c.u-f) ≤ sqN (R (model c hw)) (vec c.u-exact c hw) ↔
        exact c hw=f)) ∧
    0 < before c hw ∧ after c hw<0 := by
  have hq := primal c hw h
  refine ⟨target_load _ hq,?_,flip c hw h hf⟩
  intro f hfe
  rw [pred_rule] at hq
  rw [exact,pred_rule]
  exact affine_unique _ _ _ _ _ _ hq hfe
end Kasumi.CaseForce
#print axioms Kasumi.CaseForce.offset_Z
#print axioms Kasumi.CaseForce.center_real
#print axioms Kasumi.CaseForce.force_window
#print axioms Kasumi.CaseForce.flip
#print axioms Kasumi.CaseForce.certified
