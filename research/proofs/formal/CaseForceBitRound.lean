import CaseForceRecover

/-! The linear x contribution in the frozen cube case. The nearest masks
3 and 2 straddle a final binary64 boundary, while 20 and 28 do not. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork Kasumi.CaseForce.Binary64 Kasumi.WallLedger

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem bit_limits :
    inside cube 3 (-105776242504) (-105776242495) ∧
    inside cube 2 (-119755959462) (-119755959453) := by decide +kernel

theorem bit_bands :
    ((-105776242504:ℝ) < ticks * drag (field 3) ∧
      (ticks:ℝ) * drag (field 3) < -105776242495) ∧
    ((-119755959462:ℝ) < ticks * drag (field 2) ∧
      (ticks:ℝ) * drag (field 2) < -119755959453) := by
  have a := bracket cube (drag_bound 3) bit_limits.1
  have b := bracket cube (drag_bound 2) bit_limits.2
  norm_num only [Int.cast_neg,Int.cast_ofNat] at a b
  exact ⟨a,b⟩

theorem bit_drag :
    drag (field 2) < drag (field 3) ∧ drag (field 3) < 0 ∧
    |drag (field 3)| < |drag (field 2)| := by
  obtain ⟨⟨a,b⟩,_,d⟩ := bit_bands
  have h := neg_if (b.trans (by norm_num))
  have e := lt_of_mul_lt_mul_left (d.trans ((by norm_num :
      (-119755959453:ℝ) < -105776242504).trans a)) ticks_pos.le
  rw [abs_of_neg h,abs_of_neg (e.trans h)]
  exact ⟨e,h,neg_lt_neg e⟩

/-- Fraction of a last-place unit, counting from the lower candidate. -/
def offset57 (u : Vec Edge) := written u * 2^57 - 8852406848632216

theorem bit_offsets :
    (5181 / 10000 < offset57 (field 3) ∧ offset57 (field 3) < 5182 / 10000) ∧
    (4979 / 10000 < offset57 (field 2) ∧ offset57 (field 2) < 4980 / 10000) := by
  obtain ⟨a,b⟩ := solution_location
  obtain ⟨⟨c,d⟩,e,f⟩ := bit_bands
  have u := congrArg (fun t : ℝ => (ticks:ℝ)*t) (recover (field 3))
  have v := congrArg (fun t : ℝ => (ticks:ℝ)*t) (recover (field 2))
  dsimp only at u v
  norm_num [ticks] at a b c d e f u v
  unfold offset57
  constructor
  · constructor <;> norm_num <;> linarith only [a,b,c,d,u]
  · constructor <;> norm_num <;> linarith only [a,b,e,f,v]

/-- Exactly one scalar rounding after the exact sum. The ideal and mask 3
give 0x1.f7337959eb599p-5, but mask 2 gives 0x1.f7337959eb598p-5. -/
theorem bit_rounding :
    StrictRN projected (8852406848632217 / 2^57) ∧
    StrictRN (written (field 3)) (8852406848632217 / 2^57) ∧
    StrictRN (written (field 2)) (8852406848632216 / 2^57) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := bit_offsets
  unfold offset57 at a b c d
  refine ⟨one_ulp.2.1,?_,?_⟩
  · apply word_interior (n:=8852406848632217) (by decide) (by decide)
      <;> norm_num <;> linarith only [a,b]
  · apply word_interior (n:=8852406848632216) (by decide) (by decide)
      <;> norm_num <;> linarith only [c,d]

/-- The exact errors of masks 20 and 28 straddle zero, but both written
sums land in the open rounding cell of the ideal. -/
theorem pair_rounding :
    StrictRN (written (field 20)) (8852406848632217 / 2^57) ∧
    StrictRN (written (field 28)) (8852406848632217 / 2^57) := by
  obtain ⟨a,b⟩ := solution_location
  obtain ⟨⟨c,d⟩,⟨e,f⟩,_⟩ := pair_bands
  have u := congrArg (fun t : ℝ => (ticks:ℝ)*t) (recover (field 20))
  have v := congrArg (fun t : ℝ => (ticks:ℝ)*t) (recover (field 28))
  dsimp only at u v
  norm_num [ticks] at a b c d e f u v
  constructor
  · apply word_interior (n:=8852406848632217) (by decide) (by decide)
      <;> norm_num <;> linarith only [a,b,c,d,u]
  · apply word_interior (n:=8852406848632217) (by decide) (by decide)
      <;> norm_num <;> linarith only [a,b,e,f,v]

end Kasumi.CaseForce.Cube
#print axioms Kasumi.CaseForce.Cube.bit_limits
#print axioms Kasumi.CaseForce.Cube.bit_bands
#print axioms Kasumi.CaseForce.Cube.bit_drag
#print axioms Kasumi.CaseForce.Cube.bit_offsets
#print axioms Kasumi.CaseForce.Cube.bit_rounding
#print axioms Kasumi.CaseForce.Cube.pair_rounding
