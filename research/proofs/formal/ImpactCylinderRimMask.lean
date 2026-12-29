import ImpactCylinderRimSoft
import ImpactCylinderRimFloor

/-! A limiting pattern is constant on the four open pieces cut by the
two shear medians and the seam. All actual masks remain smooth. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def Pattern (F : ℕ → ℝ → ℝ) (x y z t : ℝ) :=
  (∀ n, ContDiff ℝ 1 (F n)) ∧ (∀ n u, F n u ∈ Icc (0:ℝ) 1) ∧ (∀ n, F n 1 = 0) ∧
  (∀ u ∈ Ioo 0 cutLow, ∀ᶠ n : ℕ in atTop, F n u = x) ∧
  (∀ u ∈ Ioo cutLow 1, ∀ᶠ n : ℕ in atTop, F n u = y) ∧
  (∀ u ∈ Ioo 1 cutHigh, ∀ᶠ n : ℕ in atTop, F n u = z) ∧
  (∀ u ∈ Ioo cutHigh 2, ∀ᶠ n : ℕ in atTop, F n u = t)

theorem first_pattern : Pattern (splitMask true) 1 0 1 0 := by
  refine ⟨split_smooth _,split_range _,?_,?_,?_,?_,?_⟩
  · intro n
    simp [splitMask,gate_off n (le_refl (0:ℝ))]
  · intro u hu
    have h := hu.2.trans cut_intervals.1.2
    filter_upwards [gate_on (sub_pos.mpr h),gate_on (sub_pos.mpr hu.2)] with n hn hn'
    simp [splitMask,chooseGate,hn,hn',gate_off n (sub_nonpos.mpr h.le)]
  · intro u hu
    exact Eventually.of_forall fun n => by
      simp [splitMask,chooseGate,gate_off n (sub_nonpos.mpr hu.1.le),gate_off n (sub_nonpos.mpr hu.2.le)]
  · intro u hu
    filter_upwards [gate_on (sub_pos.mpr hu.1),gate_on (sub_pos.mpr hu.2)] with n hn hn'
    simp [splitMask,chooseGate,hn,hn',gate_off n (sub_nonpos.mpr hu.1.le)]
  intro u hu
  have h := cut_intervals.2.1.trans hu.1
  exact Eventually.of_forall fun n => by
    simp [splitMask,chooseGate,gate_off n (sub_nonpos.mpr h.le),gate_off n (sub_nonpos.mpr hu.1.le)]

theorem second_pattern : Pattern (splitMask false) 0 1 0 1 := by
  refine ⟨split_smooth _,split_range _,?_,?_,?_,?_,?_⟩
  · intro n
    simp [splitMask,gate_off n (le_refl (0:ℝ))]
  · intro u hu
    have h := hu.2.trans cut_intervals.1.2
    exact Eventually.of_forall fun n => by
      simp [splitMask,chooseGate,gate_off n (sub_nonpos.mpr h.le),gate_off n (sub_nonpos.mpr hu.2.le)]
  · intro u hu
    filter_upwards [gate_on (sub_pos.mpr hu.2),gate_on (sub_pos.mpr hu.1)] with n hn hn'
    simp [splitMask,chooseGate,hn,hn',gate_off n (sub_nonpos.mpr hu.2.le)]
  · intro u hu
    exact Eventually.of_forall fun n => by
      simp [splitMask,chooseGate,gate_off n (sub_nonpos.mpr hu.1.le),gate_off n (sub_nonpos.mpr hu.2.le)]
  intro u hu
  have h := cut_intervals.2.1.trans hu.1
  filter_upwards [gate_on (sub_pos.mpr h),gate_on (sub_pos.mpr hu.1)] with n hn hn'
  simp [splitMask,chooseGate,hn,hn',gate_off n (sub_nonpos.mpr h.le)]

theorem third_pattern : Pattern leftMask 1 1 0 0 :=
  ⟨left_smooth,fun _ _ => rise_range _,fun n => gate_off n (sub_nonpos.mpr le_rfl),
    fun _ h => gate_on (sub_pos.mpr (h.2.trans cut_intervals.1.2)),fun _ h => gate_on (sub_pos.mpr h.2),
    fun _ h => Eventually.of_forall fun n => gate_off n (sub_nonpos.mpr h.1.le),
    fun _ h => Eventually.of_forall fun n =>
      gate_off n (sub_nonpos.mpr (cut_intervals.2.1.trans h.1).le)⟩

def cutLens {p x y z t : ℝ} {F : ℕ → ℝ → ℝ}
    (hp : 0 < p) (h : Pattern F x y z t) (n : ℕ) : Lens where
  span := fun u => 1 + p*F n u
  smooth := contDiff_const.add (contDiff_const.mul (h.1 n))
  positive := fun u => add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp.le (h.2.1 n u).1)

theorem cut_cap {p x y z t : ℝ} {F : ℕ → ℝ → ℝ}
    (hp : 0 < p) (h : Pattern F x y z t) (n : ℕ) : withinCap p (cutLens hp h n) := by
  intro u
  obtain ⟨hl,hu⟩ := h.2.1 n u
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le hl),
    add_le_add_left (mul_le_of_le_one_right hp.le hu) _⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.first_pattern
#print axioms Kasumi.Impact.Atlas.Cylinder.second_pattern
#print axioms Kasumi.Impact.Atlas.Cylinder.third_pattern
#print axioms Kasumi.Impact.Atlas.Cylinder.cut_cap
