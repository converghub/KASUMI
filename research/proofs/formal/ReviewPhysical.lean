import ReviewProduct
import BuriedFVScaled

/-! A uniform cap for the clock of the actual pressure schedules, and an
improvement at the same polynomial degree and with the same denominator. -/
noncomputable section
namespace Kasumi.InstrumentReview
open Buried BuriedFV PressureBox

variable {a : Buried.Range} {H X : List ℝ} {n : ℕ} {z : ℝ}

theorem pressure_clock (w : Schedule a H) : (increments a H).sum < 1/68 := by
  have h := sub_pos.mpr a.strong
  have pl : 0 < 3*a.lo+1 := by linarith only [a.strong]
  have de : density a = (3*a.hi+4)/2 := by
    unfold density load Buried.guard
    ring
  have eq : speed a.lo * (2*(a.lo-1)) = a.lo+3 :=
    div_mul_cancel₀ _ (show 2*(a.lo-1) ≠ 0 by positivity)
  have prod : (1+speed a.lo)*(2*(a.lo-1)) = 3*a.lo+1 := by
    linarith only [eq]
  have pw : 0 < 32*(1+speed a.lo) := by
    have hp : 0 < speed a.lo :=
      div_pos (by linarith only [a.strong]) (by positivity)
    positivity
  have eqw : 16*(3*a.lo+1)*window a = a.lo-1 := by
    rw [←prod,window]
    linear_combination (a.lo-1) * mul_div_cancel₀ (1:ℝ) pw.ne'
  have time := (mul_le_mul_of_nonneg_left w.finish
    (show 0 ≤ 16*(3*a.lo+1) by positivity)).trans_eq eqw
  have wider := mul_nonneg pl.le (sub_nonneg.mpr a.valid)
  rw [increment_sum,scale]
  apply (div_lt_iff₀ (density_pos a)).mpr
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 16*(3*a.lo+1) by positivity)
  rw [de,kappa]
  linarith only [time,wider,sq_nonneg (18*a.lo-49)]

theorem relative_width (n : ℕ) (w : Small X) (hz : 0 ≤ z) (hu : z ≤ 1) :
    (1-X.sum)*cappedGap n z X ≤ z * |stepDiff n| * (mult n 1 X - mult n 0 X) := by
  have hs := List.sum_nonneg w.nonneg
  have hp : 0 < 1+X.sum := by positivity
  have hb : 1-X.sum ≤ decay X.sum*(1+X.sum) :=
    (div_le_iff₀ hp).mp
      ((cage 0 hs (by linarith only [w.upper])).1.trans (rational_bounds 0 hs).1)
  have h := (mul_le_mul_of_nonneg_right hb (Pnonneg w (n+1)))
  have r := mul_le_mul_of_nonneg_left (width_sharp w n).1 hp.le
  have he : (1-X.sum)*P X (n+1) ≤ (1+X.sum)*(mult n 1 X - mult n 0 X) := by
    linarith only [h,r]
  have upper := (capped_width n w hz hu).2
  have h1 := mul_le_mul_of_nonneg_left upper (show 0 ≤ 1-X.sum by linarith only [w.upper])
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ z * |stepDiff n| by positivity)
  apply le_of_mul_le_mul_left _ hp
  linarith only [h1,h2]

theorem late_bound (hn : 8 ≤ n) : |stepDiff n| ≤ 16/14175 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [stepDiff,c,abs_of_nonneg,abs_of_nonpos]
  | succ n h ih =>
    obtain ⟨r,hr,hu,he⟩ := signed_ratio (n:=n) (by omega)
    rw [he,abs_mul,abs_neg,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans ih

theorem improved (w : Small X) (ht : 0 < X.sum) (hc : X.sum < 1/68)
    (hz : 0 ≤ z) (hu : z ≤ 1/68) {A : ℝ} (ha : 0 < A) (hd : |stepDiff n| ≤ A) :
    67*cappedGap n z X < A*(mult n 1 X - mult n 0 X) := by
  have hm : z ≤ 1 := by linarith only [hu]
  have hw := relative_width n w hz hm
  have hp := mul_pos (show 0 < decay X.sum from Real.exp_pos _) (Ppos w (n+1) ht)
  have hh := hp.trans_le (width_sharp w n).1
  have h₁ := mul_le_mul hu hd (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hh.le
  by_cases h : 0 < cappedGap n z X
  · have ht' := mul_lt_mul_of_pos_right hc h
    linarith only [hw,h₂,ht']
  linarith only [not_lt.mp h,mul_pos ha hh]

theorem physical_certificate (w : Schedule a H) (ht : 0 < H.sum) (hn : 1 ≤ n)
    (hz : ∀ x∈increments a H, x ≤ z) (hu : z ≤ 1/68) :
    let X := increments a H
    mult n (bot n z) X ≤ decay X.sum ∧ decay X.sum ≤ mult n (top n z) X ∧
    201*cappedGap n z X < 2*(mult n 1 X - mult n 0 X) ∧
    (8 ≤ n → 59357*cappedGap n z X < mult n 1 X - mult n 0 X) := by
  let X := increments a H
  have hc := pressure_clock w
  have hs := small_increments w
  have h : 0 < X.sum := by
    dsimp [X]
    rw [increment_sum]
    exact scale_pos a ht
  have z0 : 0 ≤ z := by
    rcases hx : X with _|⟨x,Y⟩
    · rw [hx] at h
      simp at h
    have hx' : x∈increments a H := show x∈X by rw [hx]; exact List.mem_cons_self
    exact (hs.nonneg x hx').trans (hz x hx')
  obtain ⟨l,r⟩ := enclosed hs hn hz (by linarith only [hu])
  refine ⟨l,r,?_,?_⟩
  · linarith only [improved hs h hc z0 hu (by norm_num) (diff_bound hn)]
  intro h8
  have h₁ : 0 ≤ cappedGap n z X := sub_nonneg.mpr (l.trans r)
  linarith only [h₁,improved hs h hc z0 hu (by norm_num) (late_bound h8)]

theorem fixed_cap (w : Schedule a H) (ht : 0 < H.sum) (hn : 1 ≤ n) :
    let X := increments a H
    mult n (bot n (1/68)) X ≤ decay X.sum ∧ decay X.sum ≤ mult n (top n (1/68)) X ∧
    201*cappedGap n (1/68) X < 2*(mult n 1 X - mult n 0 X) ∧
    (8 ≤ n → 59357*cappedGap n (1/68) X < mult n 1 X - mult n 0 X) := by
  apply physical_certificate w ht hn _ le_rfl
  intro x hx
  exact (List.single_le_sum (small_increments w).nonneg _ hx).trans (pressure_clock w).le

end Kasumi.InstrumentReview
#print axioms Kasumi.InstrumentReview.pressure_clock
#print axioms Kasumi.InstrumentReview.relative_width
#print axioms Kasumi.InstrumentReview.late_bound
#print axioms Kasumi.InstrumentReview.improved
#print axioms Kasumi.InstrumentReview.physical_certificate
#print axioms Kasumi.InstrumentReview.fixed_cap
