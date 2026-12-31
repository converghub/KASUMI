import ImpactGridBoxDecisionExamples
import ImpactPortRoot

/-!
The one-sweep crossover is irrational. Two threshold transcripts locate
it in an open rational interval of width 10^(−90).
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def lowerClock : ℚ :=
  353092495895529043024881673081892284783287605149027993338979598522301764333235644704183753/10^90

def leftTrial : Request :=
  ⟨lowerClock,4,1,2/5,1/500,single,by decide +kernel,by decide +kernel⟩

def rightTrial : Request :=
  ⟨lowerClock+1/10^90,4,1,2/5,1/500,single,by decide +kernel,by decide +kernel⟩

theorem crossing_irrational : Irrational crossing := by
  rintro ⟨q,hq⟩
  have hc : 0 < crossing := lt_trans (by norm_num [Port.lo] : (0:ℝ) < Port.lo) switch_at.1.1
  have hh : (0:ℝ) < q := hq.symm ▸ hc
  exact (separated (Rat.cast_pos.mp hh) Nat.one_pos 1).net.irrational.ne_zero
    ((Port.transition hh).2.1.mpr hq)

theorem left_order : resolve leftTrial .net 0 = ⟨3,.lt⟩ :=
  (confirms_iff _ _ _ _).mp (by decide +kernel)

theorem right_order : resolve rightTrial .net 0 = ⟨3,.gt⟩ :=
  (confirms_iff _ _ _ _).mp (by decide +kernel)

theorem crossing_window :
    (lowerClock:ℝ) < crossing ∧ crossing < (lowerClock:ℝ)+1/10^90 := by
  have hl := resolve_correct leftTrial .net 0
  have hr := resolve_correct rightTrial .net 0
  rw [left_order] at hl
  rw [right_order] at hr
  simp only [Compares,reading,leftTrial,rightTrial,single,meshStep,Nat.cast_one,div_one,
    Rat.cast_zero,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hl hr
  have ht : (0:ℝ) < lowerClock := Rat.cast_pos.mpr leftTrial.positive
  exact ⟨(Port.transition ht).1.mp hl,(Port.transition (by positivity)).2.2.mp hr⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.crossing_irrational
#print axioms Kasumi.Impact.Port.GridBox.left_order
#print axioms Kasumi.Impact.Port.GridBox.right_order
#print axioms Kasumi.Impact.Port.GridBox.crossing_window
