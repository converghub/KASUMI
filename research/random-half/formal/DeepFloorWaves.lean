import DeepFloorBands
import DeepFloorDeviation

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]

def deltaWeight (i : Place) := (3/1400:ℝ)*((i.2-turn).val+1-81/2)

def reflect (i : Place) : Place := (i.1, Fin.rev (i.2-turn)+turn)

theorem anti : Function.Involutive reflect := by
  intro i
  simp [reflect]

theorem reverse_weight (i : Place) : deltaWeight (reflect i) = -deltaWeight i := by
  have h := (i.2-turn).isLt
  simp only [deltaWeight,reflect,add_sub_cancel_right,Fin.val_rev]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem energy_le : Potential.energy univ deltaWeight ≤ 314496/100000 := by
  refine (sum_le_sum fun i _ => price_quad (deltaWeight i)).trans ?_
  simp only [deltaWeight,mul_pow,← sum_div,← mul_sum]
  rw [profile_sum (fun j => ((j:ℝ)+1-81/2)^2),profile_second]
  norm_num

theorem one_tail (p : ℕ) {g : Place → ℝ} (hg : ∀ i, g (reflect i) = -g i)
    (he : Potential.energy univ g ≤ 314496/100000) :
    mass univ p (fun A => exp ((∑ i ∈ A, g i)-41/5)) ≤
      (Fintype.card Place).choose p * (13/2000:ℝ) := by
  have hn : 5000 ≤ Fintype.card Place := by norm_num [Place,Label,Cell]
  have hm := Potential.moment anti hg hn (by linarith only [he]) p
  have hh : exp (-((505:ℝ)/100)) ≤ 13/2000 := by
    apply Seal.exp_upper <;> norm_num [Seal.partialExp,sum_range_succ,Nat.factorial]
  simp only [mass,sub_eq_add_neg,exp_add,← sum_mul]
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact le_trans (exp_le_exp.mpr (by linarith only [he])) hh

def surcharge (A : Finset Place) :=
  exp ((∑ i ∈ A, deltaWeight i)-41/5)+exp ((∑ i ∈ A, -deltaWeight i)-41/5)

theorem surcharge_bound (p : ℕ) :
    mass univ p surcharge ≤ (Fintype.card Place).choose p * (13/1000:ℝ) := by
  have hp := one_tail p reverse_weight energy_le
  have hn := one_tail p (g:=fun i => -deltaWeight i)
    (by intro i; simp only [reverse_weight])
    (by simpa only [Potential.energy,neg_div,Tilt.price_neg] using energy_le)
  unfold mass surcharge
  rw [sum_add_distrib]
  exact (add_le_add hp hn).trans_eq (by ring)

theorem surcharge_loss (A : Finset Place) :
    |∑ i ∈ A, deltaWeight i| ≤ 36/5+surcharge A := by
  unfold surcharge
  rw [sum_neg_distrib]
  let x := ∑ i ∈ A, deltaWeight i
  rw [abs_le]
  constructor
  · linarith only [add_one_le_exp (-x-41/5),exp_pos (x-41/5)]
  linarith only [add_one_le_exp (x-41/5),exp_pos (-x-41/5)]

theorem chop {m q : ℕ} (hm : q+m=5120) (a c : ℝ) (hc : 0 ≤ c) (x : ℕ) :
    Tail (q+x) (weights a c) (offset a c) (Extra.Multi.target (averageWeight a c) m x)
      (3360*c) ((91/15)*c) := by
  let y := (1400/3)*c
  have hy : 0 ≤ y := by unfold y; positivity
  refine ⟨fun A => y*surcharge A,?_,fun A ha => ⟨by unfold surcharge; positivity,?_⟩⟩
  · unfold mass
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (surcharge_bound _) hy).trans_eq (by unfold y; ring)
  have hf (i : Place) : weights a c i = averageWeight a c + y*deltaWeight i := by
    unfold weights averageWeight y deltaWeight
    ring
  have he : reading (weights a c) (offset a c) A = Extra.Multi.target (averageWeight a c) m x +
      y * (∑ i ∈ A, deltaWeight i) := by
    unfold reading offset Extra.Multi.target
    rw [weights_total]
    simp only [hf,sum_add_distrib,sum_const,nsmul_eq_mul,ha,← mul_sum]
    have hv : (q:ℝ)+m = 5120 := by exact_mod_cast hm
    push_cast
    linarith only [congrArg (fun x => averageWeight a c*x) hv]
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hy]
  have h := mul_le_mul_of_nonneg_left (surcharge_loss A) hy
  unfold y at *
  linarith only [h]


end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.chop
