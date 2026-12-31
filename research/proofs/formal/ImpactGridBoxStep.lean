import ImpactGridBoxPowers
import ImpactGridBoxClock

/-!
For every sweep count in the exchange format the small correction is an exact
rational, even far below the working grid. The general branch also permits arbitrary
larger counts by binary powering.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

def implicitBase (h : ℚ) := 1/(1+h)
def retained (h : ℚ) := h/(1+h)

def correction (p j : ℕ) (h : ℚ) : Box :=
  if j ≤ 32 then point ((retained h)^(j+1))
  else mul (point (retained h)) (powAt p j (retained h))

def stoppedBase (p j : ℕ) (h : ℚ) :=
  add (point (implicitBase h)) (correction p j h)

variable {h : ℚ} {p n j : ℕ}

theorem retained_range (hh : 0 < h) : 0 < retained h ∧ retained h < 1 := by
  unfold retained
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem implicit_range (hh : 0 < h) : 0 < implicitBase h ∧ implicitBase h < 1 := by
  unfold implicitBase
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem complement (hh : 0 < h) : implicitBase h + retained h = 1 := by
  rw [implicitBase,retained,←add_div,div_self (by positivity)]

theorem cast_implicit (h : ℚ) : (implicitBase h:ℝ) = 1/(1+(h:ℝ)) := by
  simp [implicitBase]

theorem cast_retained (h : ℚ) : (retained h:ℝ) = Relax.fraction h := by
  simp [retained,Relax.fraction]

theorem correction_holds (p j : ℕ) (hh : 0 < h) :
    Holds (correction p j h) (Relax.fraction h ^ (j+1)) := by
  rw [←cast_retained]
  unfold correction
  split
  · simpa only [Rat.cast_pow] using point_holds (retained h ^ (j+1))
  · rw [pow_succ']
    exact mul_holds (point_holds _) (powAt_holds p j (retained_range hh).1.le
      (retained_range hh).2.le)

theorem correction_bounds (p j : ℕ) (hh : 0 < h) :
    0 ≤ (correction p j h).lo ∧ (correction p j h).hi ≤ retained h := by
  obtain ⟨hl,hu⟩ := retained_range hh
  unfold correction
  split
  · simp only [point]
    exact ⟨(pow_pos hl _).le,(pow_le_of_le_one hl.le hu.le (Nat.succ_ne_zero j))⟩
  · have he := power_spec p j (point_holds (retained h)) hl.le hu.le
    have ha : 0 ≤ (powAt p j (retained h)).lo := he.2.1
    have hb : (powAt p j (retained h)).hi ≤ 1 := he.2.2.1
    have hc : (powAt p j (retained h)).lo ≤ (powAt p j (retained h)).hi :=
      Rat.cast_le.mp (he.1.1.trans he.1.2)
    simp only [mul,point,min_self,max_self,min_le_iff,max_le_iff,le_min_iff]
    exact ⟨⟨mul_nonneg hl.le ha,mul_nonneg hl.le (ha.trans hc)⟩,
      ⟨mul_le_of_le_one_right hl.le (hc.trans hb),mul_le_of_le_one_right hl.le hb⟩⟩

theorem correction_positive (p : ℕ) (hh : 0 < h) (hj : j ≤ 32) :
    0 < (correction p j h).lo := by
  rw [correction,if_pos hj,point]
  exact pow_pos (retained_range hh).1 _

theorem stopped_holds (p j : ℕ) (hh : 0 < h) :
    Holds (stoppedBase p j h) (Relax.factor h (eps h j)) := by
  rw [fractional (Rat.cast_pos.mpr hh),←cast_implicit]
  exact add_holds (point_holds _) (correction_holds p j hh)

theorem stopped_bounds (p j : ℕ) (hh : 0 < h) :
    0 ≤ (stoppedBase p j h).lo ∧ (stoppedBase p j h).hi ≤ 1 := by
  obtain ⟨hl,hu⟩ := correction_bounds p j hh
  exact ⟨add_nonneg (implicit_range hh).1.le hl,
    (add_le_add_left hu _).trans (complement hh).le⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.retained_range
#print axioms Kasumi.Impact.Port.GridBox.implicit_range
#print axioms Kasumi.Impact.Port.GridBox.complement
#print axioms Kasumi.Impact.Port.GridBox.cast_implicit
#print axioms Kasumi.Impact.Port.GridBox.cast_retained
#print axioms Kasumi.Impact.Port.GridBox.correction_holds
#print axioms Kasumi.Impact.Port.GridBox.correction_bounds
#print axioms Kasumi.Impact.Port.GridBox.correction_positive
#print axioms Kasumi.Impact.Port.GridBox.stopped_holds
#print axioms Kasumi.Impact.Port.GridBox.stopped_bounds
