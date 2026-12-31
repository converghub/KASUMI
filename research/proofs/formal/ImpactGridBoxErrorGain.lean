import ImpactGridBoxErrorSlope

/-!
All three normalised observables have magnitude at most one. This bounds the
denominator contribution by the width of the release alone, before division by its
positive lower endpoint.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def fractionScale (T : ℚ) (d : Grid) := (trajectoryScale d+1) * amplification T

theorem fraction_dom (ht : 0 < T) (d : Grid) : trajectoryScale d + 1 ≤ fractionScale T d :=
  le_mul_of_one_le_right (add_nonneg (trajectory_nonneg d) zero_le_one) (amplification_one ht)

theorem fraction_pos (ht : 0 < T) (d : Grid) : 0 < fractionScale T d :=
  (add_pos_of_nonneg_of_pos (trajectory_nonneg d) zero_lt_one).trans_le (fraction_dom ht d)

theorem quotient_identity (A B : Box) (hl : 0 < B.lo) (hu : 0 < B.hi) :
    width (quotient A B)*B.lo = width A + (quotient A B).lo*width B := by
  simp only [width,quotient]
  field_simp
  ring

theorem fraction_control {A : Box} (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100)
    (hw : width A ≤ trajectoryScale d * roundoff p)
    (hq : (quotient A (released p T)).lo ≤ 1) :
    width (quotient A (released p T)) ≤ fractionScale T d * roundoff p := by
  obtain ⟨hr,_,hv⟩ := release_witness p ht hu
  apply (mul_le_mul_iff_of_pos_right hr).mp
  rw [quotient_identity _ _ hr (hr.trans_le hv)]
  refine (add_le_add hw ((mul_le_of_le_one_left (sub_nonneg.mpr hv) hq).trans
    (release_control hp ht hu))).trans ?_
  rw [←add_one_mul]
  refine (le_mul_of_one_le_right (mul_nonneg (add_nonneg (trajectory_nonneg d) zero_le_one)
    (roundoff_pos p).le) (amplification_release p ht)).trans (le_of_eq ?_)
  unfold fractionScale
  ring

theorem exact_control (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    width (implicitGain p T d) ≤ fractionScale T d * roundoff p := by
  refine fraction_control hp ht hu (implicit_control p ht d) ?_
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_one]
  exact (implicitGain_holds p ht hu d).1.trans (speed_cut (cast_pos ht d) d.steps).le

theorem gain_control (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    width (finiteGain p T d) ≤ fractionScale T d * roundoff p := by
  refine fraction_control hp ht hu (stopped_control p ht d) ?_
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_one]
  refine (finiteGain_holds p ht hu d).1.trans ?_
  rw [gain_split,exactGain]
  have hh := cast_pos ht d
  linarith only [speed_cut hh d.steps,(damping_bounds hh d.steps d.j).2]

theorem damping_control (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    width (attenuation p T d ht) ≤ fractionScale T d * roundoff p := by
  rw [drop_quotient p ht hu d,width_neg]
  refine fraction_control hp ht hu (drop_control p ht hu d) ?_
  have h := (attenuation_holds p ht hu d).2
  rw [drop_quotient p ht hu d,neg,Rat.cast_neg] at h
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_one]
  have hh := cast_pos ht d
  linarith only [h,(damping_bounds hh d.steps d.j).1,(eps_bounds hh d.j).2.1]

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.fraction_dom
#print axioms Kasumi.Impact.Port.GridBox.fraction_pos
#print axioms Kasumi.Impact.Port.GridBox.quotient_identity
#print axioms Kasumi.Impact.Port.GridBox.fraction_control
#print axioms Kasumi.Impact.Port.GridBox.exact_control
#print axioms Kasumi.Impact.Port.GridBox.gain_control
#print axioms Kasumi.Impact.Port.GridBox.damping_control
