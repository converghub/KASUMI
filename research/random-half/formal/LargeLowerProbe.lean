import LargeLowerCharge

/-! An auxiliary straight exponential estimate for a small number of horizontal interval sums. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

open Real Band
variable {I : Type} [Fintype I] [DecidableEq I]
  {w : I → ℝ} {R d : ℝ}

structure Probe (w : I → ℝ) (R d : ℝ) where
  t : ℝ
  large : 5000 ≤ Fintype.card I
  slope : 0 < t
  skew : ∃ σ : I → I, Function.Involutive σ ∧ ∀ i, w (σ i) = -w i
  energy : (∑ i, Tilt.price (t*w i)) ≤ 30
  tilt : (∑ i, Tilt.price (t*w i))/(999/1000)+1/10000 ≤ t*R-d

namespace Probe
variable (G : Probe w R d)

def perm (e : Equiv.Perm I) : Probe (fun i => w (e i)) R d where
  t := G.t
  large := G.large
  slope := G.slope
  skew := by
    obtain ⟨σ,hs,hf⟩ := G.skew
    exact ⟨fun i => e.symm (σ (e i)),fun i => by simp [hs (e i)],fun i => by simp [hf]⟩
  energy := by rw [Equiv.sum_comp e (fun i => Tilt.price (G.t*w i))]; exact G.energy
  tilt := by rw [Equiv.sum_comp e (fun i => Tilt.price (G.t*w i))]; exact G.tilt

def ticket (A : Finset I) :=
  exp (G.t*signal w A-G.t*R)+exp (-G.t*signal w A-G.t*R)

theorem nonneg (A : Finset I) : 0 ≤ G.ticket A := add_nonneg (exp_pos _).le (exp_pos _).le

theorem small (A : Finset I) (ha : G.ticket A < 1) : |signal w A| ≤ R := by
  unfold ticket at ha
  have hp := lt_of_le_of_lt (le_add_of_nonneg_right (exp_pos _).le) ha
  have hn := lt_of_le_of_lt (le_add_of_nonneg_left (exp_pos _).le) ha
  rw [exp_lt_one_iff,sub_neg,neg_mul,← mul_neg] at hn
  rw [exp_lt_one_iff,sub_neg] at hp
  rw [abs_le']
  exact ⟨(lt_of_mul_lt_mul_left hp G.slope.le).le,(lt_of_mul_lt_mul_left hn G.slope.le).le⟩

theorem side (p : ℕ) {u : ℝ} (hu : |u| = G.t) :
    mass univ p (fun A => exp (u*signal w A-G.t*R)) ≤
      (Fintype.card I).choose p * exp (-d) := by
  obtain ⟨σ,hs,hf⟩ := G.skew
  have he : ∑ i, w i = 0 := by
    have hx : ∑ i, w (σ i) = ∑ i, w i := Equiv.sum_comp (hs.toPerm σ) w
    simp only [hf,sum_neg_distrib] at hx
    linarith only [hx]
  let f := fun i => 2*u*w i
  have hn (i : I) : f (σ i) = -f i := by simp only [f,hf,mul_neg]
  have ht : Potential.energy univ f = ∑ i, Tilt.price (G.t*w i) := by
    apply sum_congr rfl
    intro i _
    rw [show f i/2 = u*w i by unfold f; ring,← hu]
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_mul,Tilt.price_neg]
  have hind (A : Finset I) (i : I) : u*(w i * signs A i) =
      (if i ∈ A then f i else 0) - u*w i := by
    unfold signs f
    split <;> ring
  have hm (A : Finset I) : exp (u*signal w A-G.t*R) = Tilt.wt f A * exp (-(G.t*R)) := by
    rw [signal,mul_sum]
    simp_rw [hind]
    rw [sum_sub_distrib,sum_ite_mem univ A f,univ_inter,← mul_sum univ w u,he,mul_zero,sub_zero,
      Tilt.wt,← exp_add,sub_eq_add_neg]
  have hx := Potential.moment hs hn G.large (ht.trans_le G.energy) p
  rw [ht] at hx
  simp_rw [hm]
  rw [mass,← sum_mul]
  refine (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [G.tilt])) (Nat.cast_nonneg _)

theorem budget (p : ℕ) :
    mass univ p G.ticket ≤ (Fintype.card I).choose p * (2*exp (-d)) := by
  have hp := G.side p (abs_of_pos G.slope)
  have hn := G.side p ((abs_neg G.t).trans (abs_of_pos G.slope))
  unfold ticket mass
  rw [sum_add_distrib]
  exact (add_le_add hp hn).trans_eq (by ring)

end Probe

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Probe.budget
#print axioms Kasumi.Grid.Large.Probe.small
