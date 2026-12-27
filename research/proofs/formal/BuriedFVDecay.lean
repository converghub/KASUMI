import BuriedFVAccumulation

/-! Reference-free intervals for the squared decay, obtained from products of rational factors and two power sums. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {X : List ℝ} {x : ℝ}

variable (w : Small X)
include w
theorem combined : decay X.sum = transfer X*growth X := by
  induction X with
  | nil => simp [decay,transfer,growth]
  | cons x X ih =>
    have hd : decay (x+X.sum) = decay x * decay X.sum := by
      rw [decay,decay,decay,←exp_add]
      congr 1
      ring
    rw [List.sum_cons,hd,paired_decay (w.nonneg _ List.mem_cons_self)
      (point w List.mem_cons_self),ih (drop_head w)]
    simp only [transfer,growth,List.map_cons,List.prod_cons]
    ring

theorem decay_interval : lower X ≤ decay X.sum ∧ decay X.sum ≤ upper X := by
  rw [combined w]
  exact ⟨mul_le_mul_of_nonneg_left (growth_bound w).1 (transfer_pos w).le,
    mul_le_mul_of_nonneg_left (growth_bound w).2 (transfer_pos w).le⟩

theorem pair_le_one : transfer X ≤ 1 := by
  induction X with
  | nil => simp [transfer]
  | cons x X ih =>
    have hx := w.nonneg x List.mem_cons_self
    have hh : pair x ≤ 1 := (div_le_one (by positivity : 0 < 1+x)).mpr (by linarith)
    rw [transfer,List.map_cons,List.prod_cons]
    exact (mul_le_of_le_one_left (transfer_pos (drop_head w)).le hh).trans (ih (drop_head w))

theorem width_bound :
    upper X-lower X = transfer X*X.sum*P X 5 ∧ upper X-lower X ≤ X.sum^6 := by
  have he : upper X-lower X = transfer X*X.sum*P X 5 := by unfold upper lower; ring
  have hp := List.sum_nonneg w.nonneg
  refine ⟨he,?_⟩
  rw [he,mul_assoc,pow_succ' _ 5]
  exact (mul_le_of_le_one_left (mul_nonneg hp (Pnonneg w 5)) (pair_le_one w)).trans
    (mul_le_mul_of_nonneg_left (Pbound w 4) hp)

theorem ordered_products : 0 < lower X ∧ lower X ≤ 1 := by
  have hp := Pnonneg w 3
  have hf := Pnonneg w 5
  have hg := transfer_pos w
  refine ⟨by unfold lower adjustment; positivity,(decay_interval w).1.trans ?_⟩
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) (List.sum_nonneg w.nonneg)))

theorem linear_lower :
    1-2*X.sum ≤ transfer X := by
  induction X with
  | nil => simp [transfer]
  | cons x X ih =>
    have hw := drop_head w
    have hx := w.nonneg x List.mem_cons_self
    have ht := List.sum_nonneg hw.nonneg
    have hh : 1-2*x ≤ pair x :=
      (le_div_iff₀ (by positivity : 0 < 1+x)).mpr (by nlinarith)
    rw [List.sum_cons,transfer,List.map_cons,List.prod_cons]
    have hl : 0 ≤ 1-2*X.sum := by linarith only [hw.upper]
    have he := mul_le_mul hh (ih hw) hl (pair_pos hx (point w List.mem_cons_self)).le
    apply le_trans _ he
    linarith only [mul_nonneg hx ht]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.combined
#print axioms Kasumi.BuriedFV.decay_interval
#print axioms Kasumi.BuriedFV.pair_le_one
#print axioms Kasumi.BuriedFV.width_bound
#print axioms Kasumi.BuriedFV.ordered_products
#print axioms Kasumi.BuriedFV.linear_lower
