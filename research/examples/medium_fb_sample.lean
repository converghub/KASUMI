import medium_fb_drive
import medium_fb_relative

/-! Equal initial gas volumes with a wall of unit reference radius.
The wall carries the shell inertia in place of a lumped gas mass. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback

def vseed (n : ℕ) : Row n := fun _ => 1 / (2 * (n+1 : ℝ))

def standard (n : ℕ) (a : ℝ) : Model n where
  d := { b := 1, L := 1/8, A := 1/4, ρl := 1, ρs := 3, α := 1/4, μ := 1/32, G := 2, η := 1/16 }
  good := by constructor <;> norm_num
  ref := zero_lt_one
  m i := if i = Fin.last n then 0 else vseed n i
  interior := by
    intro i hi
    rw [if_neg hi]
    unfold vseed
    positivity
  wall := if_pos rfl
  κ _ := 3/200
  bulk := by intro i; norm_num
  p t := 1 + a * pulse t
  regular := contDiff_const.add (contDiff_const.mul pulse_smooth)

def seed (n : ℕ) : Phase n :=
  (0, fun i => (i.val+1 : ℝ) / (n+1 : ℝ), fun _ => 0, fun i => (vseed n i)^2)

theorem seed_v (n : ℕ) (i : Fin (n+1)) : V (seed n) i = vseed n i := by
  cases i using Fin.cases <;> simp [V, Q, jump, seed, vseed] <;> ring

theorem seed_good (n : ℕ) : seed n ∈ admissible n := by
  intro i
  rw [seed_v]
  have hv : 0 < vseed n i := by unfold vseed; positivity
  exact ⟨hv, pow_pos hv 2⟩

theorem seed_q (n : ℕ) : q (seed n) = 1 := by
  change (n+1 : ℝ) / (n+1 : ℝ) = 1
  exact div_self (by positivity)

theorem seed_sum (n : ℕ) : (∑ i, V (seed n) i) = 1/2 := by
  simp only [V, ← Finset.sum_div, telescope]
  rw [show Q (seed n) (Fin.last n) = 1 from seed_q n]

theorem seed_k (n : ℕ) (i : Fin (n+1)) : K (seed n) i = (V (seed n) i)^2 := by
  rw [seed_v]
  rfl

theorem seed_rest (n : ℕ) (a : ℝ) : excess (standard n a) (V (seed n)) (seed n) = 0 := by
  have hi : inside (seed n) = ∑ i, V (seed n) i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [internal, seed_k, pow_two, mul_div_cancel_right₀ _ (seed_good n i).1.ne']
  rw [excess, energy, hi, seed_sum, seed_q]
  norm_num [kinetic, h, H, seed, shellStore, standard]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.seed_v
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.seed_good
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.seed_q
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.seed_sum
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.seed_k
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.seed_rest
