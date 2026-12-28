import DeepFloorFluctuation

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {I : Type} [DecidableEq I] {U : Finset I} {p : ℕ} {f : I → ℝ}


def work (f : I → ℝ) (w : Move I) := (step f w)^2 * (amount f w.1)^2

theorem work_le (hf : amount f U = 0) (hp : balanced U.card p) :
    ∑ w ∈ moves U p, work f w ≤
      53/100 * U.card * power f U * moment U p f 2 + 2*moment U p f 4 := by
  rw [count_moves]
  simp only [moment,mass,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun A hA => ?_)
  have hu := mul_le_mul_of_nonneg_right (bounds hf hp hA).2 (sq_nonneg (amount f A))
  simp only [work,step,← sum_mul]
  unfold crossPower at hu
  linarith only [hu]

theorem cubic (x y : ℝ) :
    (x-y)*(x^3-y^3) ≤ 3/2*((x-y)^2*x^2 + (x-y)^2*y^2) := by
  linarith only [sq_nonneg ((x-y)^2)]

theorem fourth (hf : amount f U = 0) (hn : 1000 ≤ U.card) (hp : balanced U.card p) :
    moment U p f 4 ≤ 81/100 * power f U * moment U p f 2 := by
  have he := exchange hf p (fun x => x^3)
  have hi := invert U p (work f)
  have hpw (w : Move I) (hw : w ∈ moves U p) :
      step f w * ((amount f w.1)^3-(amount f (back w).1)^3) ≤
        3/2*(work f w + work f (back w)) := by
    have hs : step f (back w) = -step f w := by simp [step,back]
    have hd : step f w = amount f w.1 - amount f (back w).1 := by
      rw [(revert_move (f:=f) hw).2.2,sub_sub_cancel]; rfl
    rw [work,work,hs,neg_sq,hd]
    exact cubic _ _
  have hl := sum_le_sum hpw
  rw [he,← mul_sum,sum_add_distrib,hi] at hl
  have hh : mass U p (fun A => amount f A*(amount f A)^3) = moment U p f 4 :=
    sum_congr rfl fun _ _ => by ring
  rw [hh] at hl
  have ht : (1000:ℝ) ≤ U.card := by exact_mod_cast hn
  have hv : 0 ≤ moment U p f 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs := mul_le_mul_of_nonneg_right ht (mul_nonneg (power_pos f U) hv)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*U.card-6 by linarith only [ht])
  linarith only [hl,work_le hf hp,hs,mul_nonneg (power_pos f U) hv]

end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.work_le
#print axioms Kasumi.Grid.Deep.Spread.fourth
