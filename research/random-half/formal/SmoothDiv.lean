import SmoothCouple

/-! Discrete integration by parts with two commuting lattice translations. -/
noncomputable section
namespace Kasumi.Smooth
open Finset
variable {I : Type} [Fintype I]

private theorem sum_backward (P : Equiv.Perm I) (f g : I → ℝ) :
    (∑ i, f i * g (P.symm i)) = ∑ i, f (P i) * g i := by
  rw [← Equiv.sum_comp P (fun i => f i * g (P.symm i))]
  simp only [Equiv.symm_apply_apply]

theorem energy_backward (P : Equiv.Perm I) (f : I → ℝ) :
    energy (delta P.symm f) = energy (delta P f) := by
  unfold energy
  rw [← Equiv.sum_comp P (fun i => (delta P.symm f i)^2)]
  refine sum_congr rfl fun i _ => ?_
  simp only [delta,Equiv.symm_apply_apply]
  ring

private theorem sum_cross (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) (f g : I → ℝ) :
    (∑ i, delta Q.symm f i * delta P.symm g i) = ∑ i, delta P f i * delta Q g i := by
  have he : (∑ i, f (Q.symm i) * g (P.symm i)) = ∑ i, f (P i) * g (Q i) := by
    rw [← (P.trans Q).sum_comp (fun i => f (Q.symm i) * g (P.symm i))]
    refine sum_congr rfl fun i _ => ?_
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rw [← hPQ i,Equiv.symm_apply_apply]
  have hq : (∑ i, f (Q.symm i) * g i) = ∑ i, f i * g (Q i) := by
    rw [← Equiv.sum_comp Q (fun i => f (Q.symm i) * g i)]
    simp only [Equiv.symm_apply_apply]
  unfold delta
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  rw [sum_backward P f g,hq,he]
  ring

/-- A periodic two-dimensional divergence and its complementary
rotated difference use exactly the energy of the four differences. -/
theorem div_curl (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) (h v : I → ℝ) :
    energy (delta P h + delta Q v) + energy (delta Q.symm h - delta P.symm v) =
      (energy (delta P h) + energy (delta Q h)) +
      (energy (delta P v) + energy (delta Q v)) := by
  rw [← energy_backward Q h,← energy_backward P v]
  unfold energy
  simp only [Pi.add_apply,Pi.sub_apply,add_sq,sub_sq,sum_add_distrib,sum_sub_distrib,
    mul_assoc,← mul_sum]
  rw [sum_cross P Q hPQ]
  ring

theorem energy_paired (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (j : ℕ) (f : I → ℝ) :
    taper j * (2:ℝ)^(2*j) * (energy (delta P (tent P Q (2^j) f)) +
      energy (delta Q (tent P Q (2^j) f))) ≤
      (9/2) * (energy (block P Q (2^j) f) - energy (block P Q (2^(j+1)) f)) := by
  have hp := directional_bound P Q hPQ j f
  have hq := directional_bound Q P hPQ.symm j f
  rw [tent_comm Q P hPQ.symm,block_comm Q P hPQ.symm,block_comm Q P hPQ.symm] at hq
  linarith only [hp,hq]

theorem smooth_div_curl (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (j : ℕ) (h v : I → ℝ) :
    taper j * (2:ℝ)^(2*j) * energy (tent P Q (2^j) (delta P h + delta Q v)) ≤
      (9/2) * ((energy (block P Q (2^j) h) + energy (block P Q (2^j) v)) -
       (energy (block P Q (2^(j+1)) h) + energy (block P Q (2^(j+1)) v))) := by
  let x := tent P Q (2^j) h
  let y := tent P Q (2^j) v
  have he : tent P Q (2^j) (delta Q v) = delta Q y := by
    unfold y
    rw [tent_comm P Q hPQ,tent_delta Q P hPQ.symm,tent_comm Q P hPQ.symm]
  rw [tent_add,he,tent_delta P Q hPQ]
  have hd := congrArg (fun c : ℝ => taper j * (2:ℝ)^(2*j)*c) (div_curl P Q hPQ x y)
  have hc := mul_nonneg (mul_nonneg (taper_bounds j).1 (show 0 ≤ (2:ℝ)^(2*j) by positivity))
    (energy_nonneg (delta Q.symm x - delta P.symm y))
  dsimp only [x,y] at hd hc ⊢
  linarith only [hd,hc,energy_paired P Q hPQ j h,energy_paired P Q hPQ j v]

end Kasumi.Smooth
#print axioms Kasumi.Smooth.div_curl
#print axioms Kasumi.Smooth.smooth_div_curl
