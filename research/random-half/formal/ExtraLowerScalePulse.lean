import ExtraLowerOvertone

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Slow
open Large.Phase
variable {x u r : ℝ} {j : ℕ}
variable {I : Type} [DecidableEq I] [Fintype I] {σ : I → I} {g : I → ℝ}
    {D d κ : ℝ}


variable (hs : Function.Involutive σ) (hg : ∀ i, g (σ i) = -g i)
    (hn : 5000 ≤ Fintype.card I) (ht : Ready g D d) (hc : ReadyLow g D d κ)

include hs hg hn ht hc

set_option maxHeartbeats 600000 in
theorem pulse_avg (k : ℕ) (a : ℝ) :
    mass univ k (fun A => exp (∑ i ∈ A, g i) * pulse (3/5*((∑ i ∈ A, g i)-a))) ≤
      (Fintype.card I).choose k * exp (D-d) * (206/1000+35/100*κ) := by
  let w (A : Finset I) := exp (∑ i ∈ A, g i)
  let c (j : ℕ) (A : Finset I) := w A * cos (pitch j*((∑ i ∈ A, g i)-a))
  let M := ((Fintype.card I).choose k:ℝ) * exp (D-d)
  have h₀ : mass univ k w ≤ M := dc hs hg hn ht k
  have h (j : ℕ) (hj : 1≤j) (hj' : j≤8) : mass univ k (c j) ≤ M * debit κ j :=
    shifted hs hg hn ht hc k hj hj' a
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  have h7 := h 7 (by decide) (by decide)
  have h8 := h 8 (by decide) (by decide)
  norm_num [debit,group,Phase.toll] at h1 h2 h3 h4 h5 h6 h7 h8
  have he (A : Finset I) : 65536*(exp (∑ i ∈ A, g i) * pulse (3/5*((∑ i ∈ A, g i)-a))) =
      12870*w A + 22880*c 1 A + 16016*c 2 A + 8736*c 3 A + 3640*c 4 A + 1120*c 5 A + 240*c 6 A + 32*c 7 A + 2*c 8 A := by
    rw [mul_left_comm,Phase.spectrum]
    simp only [w,c,pitch,Nat.cast_ofNat,Nat.cast_one]
    ring
  have hn' : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
  obtain ⟨r,_,hr⟩ := hc.2
  have hκ := mul_nonneg hn' ((exp_pos _).le.trans hr)
  change _ ≤ M * _
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<65536)
  rw [mass,mul_sum]
  simp only [he,sum_add_distrib,← mul_sum]
  unfold mass at h₀ h1 h2 h3 h4 h5 h6 h7 h8
  linarith only [h₀,h1,h2,h3,h4,h5,h6,h7,h8,hn',hκ]


end Slow

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Slow.pulse_avg
