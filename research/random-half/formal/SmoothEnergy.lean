import SmoothBase

/-! The square energy of a smoothed difference is paid for by
the drop in energy from a window to the doubled window. -/
noncomputable section
namespace Kasumi.Smooth
open Finset
variable {I : Type}

def delta (P : Equiv.Perm I) (f : I → ℝ) (i : I) : ℝ := f i - f (P i)

theorem box_add (P : Equiv.Perm I) (s : ℕ) (f g : I → ℝ) :
    box P s (f + g) = box P s f + box P s g := by
  ext i
  simp only [box,Pi.add_apply,sum_add_distrib,add_div]

theorem tent_add (P Q : Equiv.Perm I) (s : ℕ) (f g : I → ℝ) :
    tent P Q s (f + g) = tent P Q s f + tent P Q s g := by
  simp only [tent,box_add]

theorem box_comm (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) (s t : ℕ) (f : I → ℝ) :
    box P s (box Q t f) = box Q t (box P s f) := by
  ext i
  unfold box
  rw [← sum_div,← sum_div,div_right_comm,sum_comm]
  apply congrArg (· / (t:ℝ))
  apply congrArg (· / (s:ℝ))
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    congrArg f ((hPQ.iterate_iterate k j) i).symm

theorem tent_comm (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) (s : ℕ) (f : I → ℝ) :
    tent P Q s f = tent Q P s f := by
  simp only [tent,box_comm P Q hPQ]

theorem box_delta (P : Equiv.Perm I) (s : ℕ) (f : I → ℝ) :
    box P s (delta P f) = delta P (box P s f) := by
  ext i
  unfold box delta
  rw [sum_sub_distrib,sub_div]
  simp only [← Function.iterate_succ_apply',← Function.iterate_succ_apply]

theorem box_delta_shift (P : Equiv.Perm I) {s : ℕ} (hs : 0 < s) (f : I → ℝ) (i : I) :
    (s:ℝ) * box P s (delta P f) i = f i - f ((P : I → I)^[s] i) := by
  unfold box delta
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hs : 0 < (s:ℝ)).ne']
  simp_rw [← Function.iterate_succ_apply']
  exact sum_range_sub' (fun j => f ((P : I → I)^[j] i)) s

theorem box_twice (P : Equiv.Perm I) {s : ℕ} (hs : 0 < s) (f : I → ℝ) (i : I) :
    2 * box P (2*s) f i = box P s f i + box P s f ((P : I → I)^[s] i) := by
  unfold box
  have e (j : ℕ) : (P : I → I)^[s+j] i = (P : I → I)^[j] ((P : I → I)^[s] i) := by
    rw [Nat.add_comm s j,Function.iterate_add_apply]
  rw [two_mul s,sum_range_add]
  simp_rw [e]
  rw [Nat.cast_add]
  have hp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  field_simp
  ring

variable [Fintype I]

theorem energy_nonneg (f : I → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_shift (P : Equiv.Perm I) (s : ℕ) (f : I → ℝ) :
    energy (fun i => f ((P : I → I)^[s] i)) = energy f :=
  sum_shift P s (fun i => (f i)^2)

theorem energy_box (P : Equiv.Perm I) {s : ℕ} (hs : 0 < s) (f : I → ℝ) :
    energy (box P s f) ≤ energy f := by
  have h : (0:ℝ) < s := Nat.cast_pos.mpr hs
  apply le_trans _ (box_total P hs (fun i => (f i)^2)).le
  refine sum_le_sum fun i _ => ?_
  have hsum := sum_mul_sq_le_sq_mul_sq (range s)
    (fun _ => (1:ℝ)) (fun j => f ((P : I → I)^[j] i))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hsum
  unfold box
  rw [div_pow,sq (s:ℝ),← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ h).mpr
    (by rw [mul_comm]; exact hsum)) h.le

theorem energy_tent (P Q : Equiv.Perm I) {s : ℕ} (hs : 0 < s) (f : I → ℝ) :
    energy (tent P Q s f) ≤ energy f :=
  (energy_box P hs _).trans ((energy_box P hs _).trans
    ((energy_box Q hs _).trans (energy_box Q hs f)))

/-- Exact one-dimensional identity. It remains valid after wraparound. -/
theorem energy_drop (P : Equiv.Perm I) {s : ℕ} (hs : 0 < s) (f : I → ℝ) :
    (s:ℝ)^2 * energy (box P s (box P s (delta P f))) =
      4 * (energy (box P s f) - energy (box P (2*s) f)) := by
  have point (i : I) :
      (s:ℝ)^2 * (box P s (box P s (delta P f)) i)^2 =
        2 * (box P s f i)^2 + 2 * (box P s f ((P : I → I)^[s] i))^2 -
        4 * (box P (2*s) f i)^2 := by
    rw [← mul_pow,box_delta P s f,box_delta_shift P hs]
    have hd := box_twice P hs f i
    nlinarith only [congrArg (fun x : ℝ => x^2) hd]
  have h := sum_congr (s₁ := univ) rfl fun i _ => point i
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  rw [sum_shift P s (fun i => (box P s f i)^2)] at h
  unfold energy
  linarith only [h]

end Kasumi.Smooth

#print axioms Kasumi.Smooth.energy_drop
