import power_consistency
import power_decide_peak
import power_decide_solver
import power_threshold_constant

/-! WP 52. The rational tests and optimizing times give necessary and sufficient guarantees for reconstruction from the entire terminal observation. The input m is the terminal ambiguity in the square root of the increment. -/
noncomputable section

namespace Kasumi.Onset.Power
open General Coupled MeasureTheory Filter Set Ignition Ignition.Piecewise
open General.Axial
variable {b U M Q a B T t η R d k u v y : ℝ} {x : X}


variable (q : Shock.Strength) (M Y Z : ℝ) {z p : Active.Mixed}
  {w v : Scalar} {D : Vec → ℝ}

def FinalEnough (b a T η : ℝ) :=
  ∃ F, Joint q M Y Z b a T η (width b T η) (fun _ => cost (level b T) T η T) F

theorem final_iff (hb : 0 ≤ b) (ha : 0 ≤ a) (hT : 0 ≤ T) (he : 0 ≤ η) :
    FinalEnough q M Y Z b a T η ↔ ∀ t ∈ Icc 0 T, cost (level b T) T η t ≤ cost (level b T) T η T :=
  (joint_iff q M Y Z hb ha hT he _ _).trans (and_iff_right le_rfl)

theorem noise_test (hb : 0 ≤ b) (ha : 0 ≤ a) (hT : 0 < T) (he : 0 ≤ η) :
    FinalEnough q M Y Z b a T η ↔ T ≤ 1 ∨ η ≤ noiseLimit (level b T) T :=
  (final_iff q M Y Z hb ha hT.le he).trans (all_times (level_one b hT.le) hT he)

open Decision
variable {B T t m e : ℚ}

theorem decision_correct (hb : 0 ≤ b) (ha : 0 ≤ a) (hT : 0 < (T:ℝ)) (he : 0 ≤ η)
    (hB : (B:ℝ) = level b T) (hm : (m:ℝ) = gap B (clock T) η 0) :
    terminal B T m = some true ↔ FinalEnough q M Y Z b a T η := by
  have h : 1 ≤ (B:ℝ) := hB.symm ▸ level_one b hT.le
  rw [measured h hT he hm,final_iff q M Y Z hb ha hT.le he,hB]

theorem impossible_at_counter (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η)
    (hB : (B:ℝ) = level b T) (hm : (m:ℝ) = gap B (clock T) η 0)
    (out : counterTime B T m = some t) :
    (t:ℝ) ∈ Ioo 0 (T:ℝ) ∧
    ¬ ∃ F, AtTime q M Y Z b a T η t (cost B T η T) F := by
  obtain ⟨j,f⟩ := counter_measured he hm out
  refine ⟨j,?_⟩
  rw [time_iff q M Y Z hb ha he (Ioo_subset_Icc_self j),hB]
  rwa [hB,← not_le] at f

theorem cutoff_check (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η)
    (hB : (B:ℝ) = level b T) {p : Enclosure} (out : solve B T e = some p) :
    (η ≤ p.noise.1 → FinalEnough q M Y Z b a T η) ∧
      ((p.noise.2:ℝ) ≤ η → ¬ FinalEnough q M Y Z b a T η) := by
  have ht := zero_lt_one.trans (verify out).long
  have h := solve_cut out he
  rw [hB] at h
  rw [final_iff q M Y Z hb ha ht.le he]
  refine ⟨h.1,fun hη h₁ => ?_⟩
  obtain ⟨s,j,g⟩ := h.2 hη
  exact not_le.mpr g (h₁ s j)

theorem guaranteed_window (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η)
    (hB : (B:ℝ) = level b T) (hm : (m:ℝ) = gap B (clock T) η 0)
    {p : Peak} (out : maximize B T m e = some p) :
    (p.time:ℝ) ∈ Ioc 0 (T:ℝ) ∧ p.high-p.low < e ∧
    (∃ F, Joint q M Y Z b a T η (width b T η) (fun _ => p.high) F) ∧
    ∀ r < (p.low:ℝ), ¬ ∃ F, AtTime q M Y Z b a T η p.time r F := by
  have j := max_measured he hm out
  have ht := j.time.1.le.trans j.time.2
  have lower := j.lower
  have upper := j.upper
  rw [hB] at lower upper
  refine ⟨j.time,j.width,(joint_iff q M Y Z hb ha ht he _ _).mpr ⟨le_rfl,upper⟩,
    fun r hr => ?_⟩
  rw [time_iff q M Y Z hb ha he (Ioc_subset_Icc_self j.time)]
  exact not_le.mpr (hr.trans_le lower)

end Kasumi.Onset.Power

end

#print axioms Kasumi.Onset.Power.final_iff
#print axioms Kasumi.Onset.Power.noise_test
#print axioms Kasumi.Onset.Power.decision_correct
#print axioms Kasumi.Onset.Power.impossible_at_counter
#print axioms Kasumi.Onset.Power.cutoff_check
#print axioms Kasumi.Onset.Power.guaranteed_window
