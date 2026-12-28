import LargeLowerCover
import Mathlib.Algebra.BigOperators.Field

/-! From the rational majorant to a tail probability below 0.294 times the exponential bound. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Phase
open Real
variable {i c : ℕ} {y : ℝ}

theorem on_interval (hi : i < 600) :
    1 ≤ ((10000+(i:ℝ))/10000)^100 * ((score i:ℝ)/(10000*80000^16)) := by
  have h : 10000*80000^16*10000^100 ≤ score i*(10000+i)^100 := of_decide_eq_true (Cert.test certificate i hi)
  have ht := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at ht
  rw [div_pow,div_mul_div_comm,one_le_div (by positivity)]
  rwa [mul_comm (_^100) (_*_),mul_comm (_^100) (score i:ℝ)]

theorem majorant (hy : 0 ≤ y) : 1 ≤ exp y * cover y := by
  by_cases h : 600 ≤ 100*y
  · have he : exp 6 ≤ exp y := exp_le_exp.mpr (by linarith only [h])
    have h6 := expHalf
    have h7 := pow_le_pow_left₀ (by norm_num) h6 12
    rw [← exp_nat_mul] at h7
    norm_num at h7
    refine le_trans ?_ (mul_le_mul (h7.trans he) (cover_base y) (by norm_num) (exp_pos _).le)
    norm_num
  let i := ⌊100*y⌋₊
  have hlo : (i:ℝ) ≤ 100*y := Nat.floor_le (by positivity)
  have hhi : 100*y ≤ (i:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hi : i < 600 := by
    have hu : (i:ℝ) < 600 := by linarith only [hlo,h]
    exact_mod_cast hu
  exact (on_interval hi).trans (mul_le_mul (step_exp hlo) (score_le hlo hhi)
    (by positivity) (exp_pos _).le)

variable {I : Type} [DecidableEq I] {σ : I → I} {g : I → ℝ}
variable [Fintype I] {D d : ℝ} (hs : Function.Involutive σ) (hg : ∀ i, g (σ i) = -g i)
    (hn : 5000 ≤ Fintype.card I) (ht : Ready g D d)
include hn ht hs hg

theorem mean (k : ℕ) :
    mass univ k (fun A => exp ((∑ i ∈ A, g i)-D)*cover ((∑ i ∈ A, g i)-D)) ≤
      (Fintype.card I).choose k * ((294/1000)*exp (-d)) := by
  let M := ((Fintype.card I).choose k:ℝ)*exp (D-d)
  let w (A : Finset I) := exp (∑ i ∈ A, g i)
  let f (b : ℕ) (A : Finset I) := w A*pulse ((∑ i ∈ A, g i)-(D+b/100))
  have hm : mass univ k w ≤ M := dc hs hg hn ht k
  have hp (b : ℕ) : mass univ k (f b) ≤ M*(215/1000) := pulse_avg hs hg hn ht k (D+b/100)
  have hu : 0 ≤ M := by unfold M; positivity
  have he (A : Finset I) :
      exp ((∑ i ∈ A, g i)-D)*cover ((∑ i ∈ A, g i)-D) =
        exp (-D)*((64*w A + 10072*f 10 A + 2236*f 126 A + 723*f 227 A + 244*f 322 A +
          71*f 414 A)/10000) := by
    unfold cover f w
    rw [sub_eq_add_neg (∑ i ∈ A, g i) D,exp_add]
    simp only [sub_add_eq_sub_sub,sub_eq_add_neg]
    ring
  rw [mass]
  simp only [he,← mul_sum,← sum_div,sum_add_distrib]
  have hM : exp (-D)*M = ((Fintype.card I).choose k:ℝ)*exp (-d) := by
    unfold M
    rw [mul_left_comm,← exp_add,show -D+(D-d) = -d by ring]
  have hx : ((Fintype.card I).choose k:ℝ) * ((294/1000)*exp (-d)) = exp (-D)*(M*(294/1000)) :=
    by rw [← mul_assoc (exp (-D)),hM]; ring
  rw [hx]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold mass at hm hp
  linarith only [hm,hu,hp 10,hp 126,hp 227,hp 322,hp 414]

end Phase

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Phase.majorant
#print axioms Kasumi.Grid.Large.Phase.mean
