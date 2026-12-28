import LargeLowerTrim

/-! Control each of the first eight frequencies after exponential tilting. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Phase
open Real
variable {I : Type} [DecidableEq I] {σ : I → I} {i j : I}
    {f : I → ℂ} {g : I → ℝ}

def gap (a : ℕ) : ℝ := if a=0 then 0 else if a≤2 then 4 else if a=3 then 3 else 3/2
def toll (a : ℕ) : ℝ := if a=0 then 1 else if a≤2 then 19/1000 else if a=3 then 1/20 else 9/40

theorem toll_nonneg (a : ℕ) : 0 ≤ toll a := by unfold toll; split_ifs <;> norm_num

theorem expHalf : 164872 / 100000 ≤ exp (1/2) := by
  have hh : |(1:ℝ)/2| = 1/2 := abs_of_pos (by norm_num)
  have hu := (abs_le.mp (exp_bound (by rw [hh]; norm_num : |(1:ℝ)/2| ≤ 1) (by decide : 0<8))).1
  rw [hh] at hu
  norm_num [sum_range_succ,Nat.factorial] at hu
  linarith only [hu]

theorem e_inv (n : ℕ) : exp (-(n*(1/2:ℝ))) ≤ 1/(164872/100000)^n := by
  rw [exp_neg,exp_nat_mul,one_div (_^n)]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ (by norm_num) expHalf _)

theorem toll_ok (a : ℕ) : exp (-gap a) ≤ toll a := by
  have h₁ := e_inv 8
  have h₂ := e_inv 6
  have h₃ := e_inv 3
  norm_num at h₁ h₂ h₃
  unfold toll gap
  split_ifs <;> norm_num <;> linarith only [h₁,h₂,h₃]

def effort [Fintype I] (g : I → ℝ) (a : ℕ) :=
  Potential.energy univ (fun i => trim a (g i))

def Ready [Fintype I] (g : I → ℝ) (D d : ℝ) :=
  ∀ a ≤ 4, effort g a ≤ 30 ∧ effort g a/(999/1000)+1/10000 ≤ D-d-gap a

variable [Fintype I] {D d : ℝ} {k j : ℕ}
    (hs : Function.Involutive σ) (hg : ∀ i, g (σ i) = -g i)
    (hn : 5000 ≤ Fintype.card I) (ht : Ready g D d)

include hn ht hs hg

theorem payment {a : ℕ} (ha : a ≤ 4) (k : ℕ) :
    Tilt.Z univ k (fun i => trim a (g i)) ≤
      (Fintype.card I).choose k * exp (D-d) * toll a := by
  have h1 (i : I) : trim a (g (σ i)) = -trim a (g i) := by rw [hg,trim_neg]
  have h2 := Potential.moment (f:=fun i => trim a (g i)) hs h1 hn (ht _ ha).1 k
  refine h2.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (exp_le_exp.mpr (ht _ ha).2).trans ?_
  rw [sub_eq_add_neg _ (gap a),exp_add]
  exact mul_le_mul_of_nonneg_left (toll_ok _) (exp_pos _).le

theorem dc (k : ℕ) :
    Tilt.Z univ k g ≤ (Fintype.card I).choose k * exp (D-d) := by
  simpa only [trim_same,toll,if_true,mul_one] using payment hs hg hn ht (by decide : 0≤4) k

theorem harmonic (k : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8) :
    ‖Z univ k (fun i => mix (g i) (j*g i))‖ ≤
      (Fintype.card I).choose k * exp (D-d) * toll (band j) := by
  refine le_trans ?_ (payment hs hg hn ht (band_range j).2 k)
  apply compare hs
  · intro i
    simp only [hg,mul_neg,mix_neg]
  · intro i
    simp only [hg,trim_neg]
  · intro i he
    have hh := congrArg Complex.re he
    simp only [re_mix,Complex.zero_re] at hh
    rw [hh,trim_zero]
  · exact fun i => damp hj hj' _
  exact fun _ _ => mem_univ _

theorem shifted (k : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8) (a : ℝ) :
    mass univ k (fun A => exp (∑ i ∈ A, g i) * cos (j*((∑ i ∈ A, g i)-a))) ≤
      (Fintype.card I).choose k * exp (D-d) * toll (band j) := by
  let v := Complex.exp (mix 0 (-(j*a)))
  let z := Z univ k (fun i => mix (g i) (j*g i))
  have he (A : Finset I) :
      (v * Complex.exp (∑ i ∈ A, mix (g i) (j*g i))).re =
        exp (∑ i ∈ A, g i) * cos (j*((∑ i ∈ A, g i)-a)) := by
    unfold v
    rw [← Complex.exp_add,Complex.exp_re]
    simp only [Complex.add_re,Complex.add_im,Complex.re_sum,Complex.im_sum,re_mix,im_mix,
      zero_add,← mul_sum]
    ring_nf
  have hv : ‖v‖=1 := by simp [v,Complex.norm_exp]
  have hu := Complex.re_le_norm (v*z)
  rw [norm_mul,hv,one_mul] at hu
  refine le_trans ?_ (hu.trans (harmonic hs hg hn ht k hj hj'))
  unfold z Z mass
  rw [mul_sum,Complex.re_sum]
  exact le_of_eq (sum_congr rfl fun A _ => (he A).symm)

end Phase

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Phase.shifted
#print axioms Kasumi.Grid.Large.Phase.dc
