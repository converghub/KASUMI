import ImpactLensExactTemplate
import ImpactCylinderRimCuts

/-! Exact dyadic bisection of the two shear medians. A single integer specifies the transition width and both rational cut positions. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


open scoped Topology

def width (n : ℕ) : ℚ := (1/2:ℚ)^n

def cutAt (m : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 =>
    let z := cutAt m n
    let s := z + width n
    if s^3 ≤ m then s else z

def trial (n : ℕ) : Template := ⟨width n,cutAt (1/2) n,cutAt (9/2) n⟩

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_half (n : ℕ) : 2 * (width (n+1) : ℝ) = width n := by
  simp [width,pow_succ]
  ring

theorem width_limit : Tendsto (fun n => (width n : ℝ)) atTop (𝓝 0) := by
  simpa only [width,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)

variable {m : ℚ} {z : ℝ}

theorem cut_bracket (hz : z ∈ Icc (0:ℝ) 2) (hm : z^3 = (m:ℝ)) (n : ℕ) :
    0 ≤ (cutAt m n : ℝ) ∧ (cutAt m n : ℝ) ≤ z ∧ z ≤ (cutAt m n : ℝ)+2*(width n : ℝ) := by
  induction n with
  | zero =>
    simpa [width,cutAt] using hz
  | succ n ih =>
    have hp : 0 < (width n : ℝ) := by exact_mod_cast width_pos n
    have hk : 0 ≤ (cutAt m n : ℝ) + (width n : ℝ) := add_nonneg ih.1 hp.le
    have he : ((cutAt m n + width n)^3 ≤ m) ↔ (cutAt m n : ℝ) + (width n : ℝ) ≤ z := by
      rw [←Rat.cast_le (K:=ℝ),Rat.cast_pow,Rat.cast_add,←hm,pow_le_pow_iff_left₀ hk hz.1 (by decide)]
    rw [cutAt,width_half]
    split
    · next h =>
      rw [Rat.cast_add]
      exact ⟨hk,he.mp h,by linarith only [ih.2.2]⟩
    next h => exact ⟨ih.1,ih.2.1,(lt_of_not_ge (he.not.mp h)).le⟩

theorem cut_limit (hz : z ∈ Icc (0:ℝ) 2) (hm : z^3 = (m:ℝ)) :
    Tendsto (fun n => (cutAt m n : ℝ)) atTop (𝓝 z) := by
  have hl : Tendsto (fun n => z - 2*(width n : ℝ)) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds (x:=z) |>.sub (width_limit.const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (cut_bracket hz hm n).2.2) (fun n => (cut_bracket hz hm n).2.1)

theorem lower_limit : Tendsto (fun n => ((trial n).a : ℝ)) atTop (𝓝 cutLow) :=
  cut_limit (m:=1/2) ⟨cut_intervals.1.1.le,cut_intervals.1.2.le.trans (by norm_num)⟩
    (by simpa using cut_low_cube)

theorem upper_limit : Tendsto (fun n => ((trial n).b : ℝ)) atTop (𝓝 cutHigh) :=
  cut_limit (m:=9/2) ⟨zero_le_one.trans cut_intervals.2.1.le,cut_intervals.2.2.le⟩
    (by simpa using cut_high_cube)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.width_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.width_half
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.width_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cut_bracket
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cut_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.lower_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.upper_limit
