import BuriedFVSchedule

/-! All finite step lists, including zero increments. Positive elapsed time suffices for strict ordering. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

theorem local_envelope (ht : t ∈ Icc 0 (window a)) :
    0 < damping a predictor t ∧ damping a predictor t ≤ exp (-scale a t) ∧
    exp (-scale a t) ≤ damping a implicitStep t ∧ damping a implicitStep t ≤ 1 := by
  have hx := scale_nonneg a ht.1
  have h1 : 0 < 1+scale a t := by positivity
  unfold damping
  refine ⟨by linarith only [window_clock ht],by linarith only [add_one_le_exp (-scale a t)],?_,?_⟩
  · rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) h1]
    linarith only [add_one_le_exp (scale a t)]
  exact (div_le_iff₀ h1).mpr (by linarith)

theorem local_strict (a : Range) (ht : 0 < t) :
    damping a predictor t < exp (-scale a t) ∧
    exp (-scale a t) < damping a implicitStep t ∧ damping a implicitStep t < 1 := by
  have hx := scale_pos a ht
  have h1 : 0 < 1+scale a t := by positivity
  unfold damping
  refine ⟨by linarith only [add_one_lt_exp (neg_ne_zero.mpr hx.ne')],?_,?_⟩
  · rw [exp_neg,one_div,inv_lt_inv₀ (exp_pos _) h1]
    linarith only [add_one_lt_exp hx.ne']
  exact (div_lt_one h1).mpr (by linarith)

structure OrderedGains (a : Range) (H : List ℝ) : Prop where
  positive : 0 < gain a predictor H
  forward : gain a predictor H ≤ exp (-scale a H.sum)
  backward : exp (-scale a H.sum) ≤ gain a implicitStep H
  bounded : gain a implicitStep H ≤ 1
  linear : 1-scale a H.sum ≤ gain a predictor H

theorem envelope (w : Schedule a H) : OrderedGains a H := by
  induction H with
  | nil =>
    constructor <;> simp [gain,scale]
  | cons u J ih =>
    obtain ⟨hp,hq,hr,hs⟩ := local_envelope (entry w List.mem_cons_self)
    have e := ih (earlier w)
    have hv := exp_pos (-scale a u)
    have hc := (exp_pos _).le.trans e.backward
    constructor <;> simp only [gain_cons,List.sum_cons,scale_add,neg_add,exp_add]
    · exact mul_pos hp e.positive
    · exact mul_le_mul hq e.forward e.positive.le hv.le
    · exact mul_le_mul hr e.backward (exp_pos _).le (hv.le.trans hr)
    · exact (mul_le_mul_of_nonneg_right hs hc).trans (by simpa using e.bounded)
    have ht := scale_nonneg a ((entry w List.mem_cons_self).1)
    have hj := scale_nonneg a (allowed_time (earlier w)).1
    have he := mul_le_mul_of_nonneg_left e.linear hp.le
    unfold damping at he ⊢
    linarith only [he,mul_nonneg ht hj]

theorem strict_envelope (w : Schedule a H) (ht : 0 < H.sum) :
    gain a predictor H < exp (-scale a H.sum) ∧
    exp (-scale a H.sum) < gain a implicitStep H ∧ gain a implicitStep H < 1 := by
  induction H with
  | nil => simp at ht
  | cons u J ih =>
    have hj := earlier w
    have e := envelope hj
    rcases (entry w List.mem_cons_self).1.eq_or_lt with hu|hu
    · subst u
      simp only [List.sum_cons,zero_add] at ht
      simpa [gain_cons,damping,scale] using ih hj ht
    obtain ⟨hp,hq,hr⟩ := local_strict a hu
    have hv := exp_pos (-scale a u)
    have hc := lt_of_lt_of_le (exp_pos _) e.backward
    rw [gain_cons,gain_cons,List.sum_cons,scale_add,neg_add,exp_add]
    exact ⟨(mul_lt_mul_of_pos_right hp e.positive).trans_le
      (mul_le_mul_of_nonneg_left e.forward hv.le),
      (mul_lt_mul_of_pos_right hq (exp_pos _)).trans_le
        (mul_le_mul_of_nonneg_left e.backward (hv.trans hq).le),
      (mul_lt_mul_of_pos_right hr hc).trans_le (by simpa using e.bounded)⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.local_envelope
#print axioms Kasumi.BuriedFV.local_strict
#print axioms Kasumi.BuriedFV.envelope
#print axioms Kasumi.BuriedFV.strict_envelope
