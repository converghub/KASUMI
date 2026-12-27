import BoxPower

/-! The exponential lower factor and rational upper factor depend only on the total clock. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

open BuriedFV
variable {X : List ℝ} {x : ℝ}

theorem largest (w : Small X) : ∃ y, 0≤y ∧ (∀ z∈X, z≤y) ∧ (y=0 ∨ y∈X) := by
  induction X with
  | nil => exact ⟨0,le_rfl,by simp,Or.inl rfl⟩
  | cons x X ih =>
    obtain ⟨y,hy,hl,hi⟩ := ih (drop_head w)
    by_cases hc : x≤y
    · exact ⟨y,hy,by simpa using And.intro hc hl,hi.imp_right fun h => List.mem_cons_of_mem _ h⟩
    exact ⟨x,w.nonneg x List.mem_cons_self,by
      simp only [List.forall_mem_cons,le_refl,true_and]
      exact fun z hz => (hl z hz).trans (le_of_not_ge hc),Or.inr List.mem_cons_self⟩

theorem moment_cap (w : Small X) (n : ℕ) (hh : ∀ z∈X, z≤x) :
    P X (n+1)≤X.sum*x^n := by
  induction X with
  | nil => simp [P]
  | cons z X ih =>
    have hz := w.nonneg z List.mem_cons_self
    have hl := hh z List.mem_cons_self
    rw [Pcons,List.sum_cons,add_mul,pow_succ']
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hl n) hz)
      (ih (drop_head w) (fun y hy => hh y (List.mem_cons_of_mem _ hy)))

theorem mixed (w : Small X) (n : ℕ) :
    P X 3 * P X (n+1) ≤ X.sum^2 * P X (n+2) := by
  obtain ⟨y,hy,hl,hi⟩ := largest w
  have h₀ := List.sum_nonneg w.nonneg
  have hh : y^(n+2)≤P X (n+2) := by
    rcases hi with h|h
    · simpa [h] using Pnonneg w (n+2)
    exact List.single_le_sum
      (show ∀ z ∈ X.map (fun z => z^(n+2)), 0≤z from
       List.forall_mem_map.mpr (fun z hz => pow_nonneg (w.nonneg z hz) _)) _
      (List.mem_map_of_mem h)
  refine (mul_le_mul (moment_cap w 2 hl) (moment_cap w n hl) (Pnonneg w _)
    (mul_nonneg h₀ (sq_nonneg _))).trans ?_
  rw [mul_mul_mul_comm,←sq,mul_comm (y^2),←pow_add]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem decay_cap (w : Small X) :
    decay X.sum≤transfer X*(1+P X 3) := by
  refine (decay_interval w).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (transfer_pos w).le
  have h5 : P X 5≤1/196*P X 3 := by
    refine (tail_cap w).trans (mul_le_mul_of_nonneg_right ?_ (Pnonneg w _))
    have he := pow_le_pow_left₀ (List.sum_nonneg w.nonneg) w.upper 2
    norm_num at he
    exact he
  unfold adjustment
  linarith only [Pnonneg w 3,h5,mul_le_mul_of_nonneg_right w.upper (Pnonneg w 5)]

theorem width_sharp (w : Small X) (n : ℕ) :
    decay X.sum * P X (n+1)≤mult n 1 X - mult n 0 X ∧
    (1+X.sum)*(mult n 1 X - mult n 0 X)≤P X (n+1) := by
  have he := product_cage n w
  refine ⟨?_,(mul_le_mul_of_nonneg_right (denominator_bound w)
    (sub_nonneg.mpr (he.left.trans he.right))).trans (mult_upper n w)⟩
  refine (mul_le_mul_of_nonneg_right (decay_cap w) (Pnonneg w (n+1))).trans ?_
  rw [mul_assoc,add_mul,one_mul]
  have hh : X.sum^2≤1 := pow_le_one₀ (List.sum_nonneg w.nonneg) (by linarith only [w.upper])
  refine le_trans ?_ (mult_lower n w)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((mixed w n).trans (mul_le_of_le_one_left (Pnonneg w _) hh))) (transfer_pos w).le

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.largest
#print axioms Kasumi.PressureBox.moment_cap
#print axioms Kasumi.PressureBox.mixed
#print axioms Kasumi.PressureBox.decay_cap
#print axioms Kasumi.PressureBox.width_sharp
