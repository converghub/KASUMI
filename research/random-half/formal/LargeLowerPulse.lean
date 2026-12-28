import LargeLowerHarmonic

/-! The sixteenth cosine power has nine Fourier coefficients after pairing opposite frequencies. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Phase
open Real
variable {I : Type} [DecidableEq I] {σ : I → I} {i j : I}
    {f : I → ℂ} {g : I → ℝ}

def pulse (x : ℝ) := cos (x/2)^16

theorem pulse_pos (x : ℝ) : 0 ≤ pulse x := by
  unfold pulse
  positivity

theorem spectrum (x : ℝ) : 65536*pulse x = 12870 +
    22880*cos (1*x) +
    16016*cos (2*x) +
    8736*cos (3*x) +
    3640*cos (4*x) +
    1120*cos (5*x) +
    240*cos (6*x) +
    32*cos (7*x) +
    2*cos (8*x) := by
  have step (j : ℝ) : cos ((j+1)*x) = 2*cos x*cos (j*x) - cos ((j-1)*x) := by
    rw [add_mul,sub_mul,one_mul,cos_add,cos_sub]
    ring
  have h2 := step 1
  have h3 := step 2
  have h4 := step 3
  have h5 := step 4
  have h6 := step 5
  have h7 := step 6
  have h8 := step 7
  norm_num at h2 h3 h4 h5 h6 h7 h8
  rw [pulse,show cos (x/2)^16 = (cos (x/2)^2)^8 by ring,cos_sq,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),h8,h7,h6,h5,h4,h3,h2]
  ring

variable [Fintype I] {D d : ℝ} (hs : Function.Involutive σ) (hg : ∀ i, g (σ i) = -g i)
    (hn : 5000 ≤ Fintype.card I) (ht : Ready g D d)
include hn ht hs hg

set_option maxHeartbeats 600000 in
theorem pulse_avg (k : ℕ) (a : ℝ) :
    mass univ k (fun A => exp (∑ i ∈ A, g i) * pulse ((∑ i ∈ A, g i)-a)) ≤
      (Fintype.card I).choose k * exp (D-d) * (215/1000) := by
  let w (A : Finset I) := exp (∑ i ∈ A, g i)
  let c (j : ℕ) (A : Finset I) := w A * cos (j*((∑ i ∈ A, g i)-a))
  let M := ((Fintype.card I).choose k:ℝ) * exp (D-d)
  have h₀ : mass univ k w ≤ M := dc hs hg hn ht k
  have h (j : ℕ) (hj : 1≤j) (hj' : j≤8) : mass univ k (c j) ≤ M * toll (band j) :=
    shifted hs hg hn ht k hj hj' a
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  have h7 := h 7 (by decide) (by decide)
  have h8 := h 8 (by decide) (by decide)
  norm_num [band,toll] at h1 h2 h3 h4 h5 h6 h7 h8
  have he (A : Finset I) : 65536*(exp (∑ i ∈ A, g i) * pulse ((∑ i ∈ A, g i)-a)) =
      12870*w A + 22880*c 1 A + 16016*c 2 A + 8736*c 3 A + 3640*c 4 A + 1120*c 5 A + 240*c 6 A + 32*c 7 A + 2*c 8 A := by
    rw [mul_left_comm,spectrum]
    simp only [w,c,Nat.cast_ofNat,Nat.cast_one]
    ring
  have hn' : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
  change _ ≤ M * _
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<65536)
  rw [mass,mul_sum]
  simp only [he,sum_add_distrib,← mul_sum]
  unfold mass at h₀ h1 h2 h3 h4 h5 h6 h7 h8
  linarith only [h₀,h1,h2,h3,h4,h5,h6,h7,h8,hn']

end Phase

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Phase.pulse_avg
#print axioms Kasumi.Grid.Large.Phase.spectrum
