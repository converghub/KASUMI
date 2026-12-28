import ExtraLowerPitch

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Slow
open Large.Phase
variable {x u r : ℝ} {j : ℕ}
variable {I : Type} [DecidableEq I] [Fintype I] {σ : I → I} {g : I → ℝ}
    {D d κ : ℝ}


def ReadyLow (g : I → ℝ) (D d κ : ℝ) :=
  Potential.energy univ (fun i => slice (g i)) ≤ 30 ∧ ∃ r : ℝ,
    Potential.energy univ (fun i => slice (g i))/(999/1000)+1/10000 ≤ D-d-r ∧
      exp (-r) ≤ κ

def debit (κ : ℝ) (j : ℕ) := if j=1 then κ else Phase.toll (group j)

variable (hs : Function.Involutive σ) (hg : ∀ i, g (σ i) = -g i)
    (hn : 5000 ≤ Fintype.card I) (ht : Ready g D d) (hc : ReadyLow g D d κ)

include hs hg hn ht hc

theorem settle (k : ℕ) :
    Tilt.Z univ k (fun i => shrink j (g i)) ≤
      (Fintype.card I).choose k * exp (D-d) * debit κ j := by
  by_cases he : j=1
  · simp only [he,shrink,debit,if_true]
    have h1 (i : I) : slice (g (σ i)) = -slice (g i) := by rw [hg,slice_neg]
    have h2 := Potential.moment (f:=fun i => slice (g i)) hs h1 hn hc.1 k
    obtain ⟨r,hr,hκ⟩ := hc.2
    refine h2.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (exp_le_exp.mpr hr).trans ?_
    rw [sub_eq_add_neg _ r,exp_add]
    exact mul_le_mul_of_nonneg_left hκ (exp_pos _).le
  simp only [shrink,debit,if_neg he]
  exact payment hs hg hn ht (show group j ≤ 4 by unfold group; split_ifs <;> omega) k

theorem harmonic (k : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8) :
    ‖Z univ k (fun i => mix (g i) (pitch j*g i))‖ ≤
      (Fintype.card I).choose k * exp (D-d) * debit κ j := by
  refine le_trans ?_ (settle hs hg hn ht hc (j:=j) k)
  apply compare hs
  · intro i
    simp only [hg,mul_neg,mix_neg]
  · intro i
    simp only [hg,shrink_neg]
  · intro i he
    have hh := congrArg Complex.re he
    simp only [re_mix,Complex.zero_re] at hh
    rw [hh,shrink_zero]
  · exact fun i => damp hj hj' _
  exact fun _ _ => mem_univ _

theorem shifted (k : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8) (a : ℝ) :
    mass univ k (fun A => exp (∑ i ∈ A, g i) * cos (pitch j*((∑ i ∈ A, g i)-a))) ≤
      (Fintype.card I).choose k * exp (D-d) * debit κ j := by
  let v := Complex.exp (mix 0 (-(pitch j*a)))
  let z := Z univ k (fun i => mix (g i) (pitch j*g i))
  have he (A : Finset I) :
      (v * Complex.exp (∑ i ∈ A, mix (g i) (pitch j*g i))).re =
        exp (∑ i ∈ A, g i) * cos (pitch j*((∑ i ∈ A, g i)-a)) := by
    unfold v
    rw [← Complex.exp_add,Complex.exp_re]
    simp only [Complex.add_re,Complex.add_im,Complex.re_sum,Complex.im_sum,re_mix,im_mix,
      zero_add,← mul_sum]
    ring_nf
  have hv : ‖v‖=1 := by simp [v,Complex.norm_exp]
  have hu := Complex.re_le_norm (v*z)
  rw [norm_mul,hv,one_mul] at hu
  refine le_trans ?_ (hu.trans (harmonic hs hg hn ht hc k hj hj'))
  unfold z Z mass
  rw [mul_sum,Complex.re_sum]
  exact le_of_eq (sum_congr rfl fun A _ => (he A).symm)


end Slow

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Slow.shifted
#print axioms Kasumi.Grid.Extra.Slow.settle
