import ImpactReleaseLawPositive
import ImpactReleaseFieldFan

/-! Compare directly with the mechanical field and its test. Inside
the reflected fan the probe detects both drag and transverse conduction
in each strip, even though shock and viscous production there vanish. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge MeasureTheory
open Kasumi.Impact.Film.Second (Detects InteriorTest)

variable (d : Setup) {S : Stack} (w : Window S) (b : Bool)

theorem outer_test {φ : Bool → Scalar} (h : OuterZero w φ) : InteriorTest w φ :=
  ⟨fun j z hz => h j z (.inr (.inr (.inr (.inr hz)))),
    fun j z hz => h j z (.inl hz),fun j z hz => h j z (.inr (.inl hz)),
    fun j z hz => h j z (.inr (.inr (.inl hz))),
    fun j z hz => h j z (.inr (.inr (.inr (.inl hz))))⟩

theorem mechanical_detects : Detects w (probe w) := by
  refine ⟨fun j _ hz => probe_pos w j hz,?_⟩
  intro t x v ha he hl hr hu hv
  rw [probe]
  refine (w.probe_pos _).mpr ⟨ha,he.trans (S.time_pos.trans w.late),
    w.left_neg.trans hl,hr.trans w.right_gt,?_,?_,hu,hv⟩
  · change (0 : ℝ) < (1 + -1 + 1) / 2
    norm_num
  change ((1 : ℝ) + -1 + 1) / 2 < 1
  norm_num

theorem fan_strict (hn : Expanding S) {z : X} (hz : z ∈ w.box) (hf : inFan S z) (hi : w.inside z) :
    0 < term d b S 0 z ∧ term d b S 1 z = 0 ∧
    0 < term d b S 2 z ∧ term d b S 3 z = 0 := by
  have h := selected_sound w hn hz hf
  have hy := hz.2.2.1
  have hp := temp_pos d _ _ _ _ b false h hy
  have hv : y b z ≠ 0 := by
    obtain ⟨_,_,_,_,hl,hr,_⟩ := hi
    cases b <;> simp [y] <;> linarith only [hl,hr]
  have hg : sign b + y b z ≠ 0 := by
    intro he
    have k := congrArg (sign b * ·) he
    simp only [mul_add,←pow_two,sign_sq,mul_zero] at k
    exact (add_pos_of_pos_of_nonneg one_pos (distance_bounds b z hy).1).ne' k
  simp only [term,if_pos hf]
  exact ⟨div_pos (mul_pos (Fan.rho_pos _ _ h) (sq_pos_of_pos (drift_pos d _))) hp,rfl,
    div_pos (mul_pos (transverse_pos d _ _ _ _ b h hy hv)
      (sq_pos_of_ne_zero (mul_ne_zero (Fan.temperature _ _ 0 _ _ h).ne' hg))) (sq_pos_of_pos hp),rfl⟩

variable (ho : S.Oriented) (hn : Expanding S) (ht : d.start ≤ w.start)
include ho hn ht

theorem fan_contribution (c : Fin 4) (hc : c = 0 ∨ c = 2) {φ : Bool → Scalar}
    (hp : ContDiff ℝ 1 (φ b)) (hd : Detects w φ) :
    0 < ∫ z in fanRegion w, φ b z * term d b S c z := by
  have hs := fan_subset d w ho hn
  have hi := ae_restrict_of_ae_restrict_of_subset hs (box_interior w)
  have he := Partition.beside_ae S.arrive w.finish (reverseLine S) (reverseLine S) (forward S)
  apply fan_positive w hn ((term_integrable d w b c ho hn ht hp).mono_set hs)
  filter_upwards [Apex.ae_region (fan_ordered w hn),ae_restrict_of_ae he,hi] with z hz hk hz'
  have hl : ¬ z 1 ≤ pos (reverseLine S) (z 0) :=
    fun hu => hk ⟨hz.1.1,⟨hz.1.2.1.1,hu⟩,hz.1.2.2⟩ hz.1
  have h := fan_strict d w b hn (hs hz.1) ⟨hz.2,not_le.mp hl,hz.1.2.1.2⟩ hz'
  have ha : 0 < term d b S c z := hc.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2.2.1)
  exact mul_pos (hd.interior b z hz') ha

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.outer_test
#print axioms Kasumi.Impact.Film.Release.Second.mechanical_detects
#print axioms Kasumi.Impact.Film.Release.Second.fan_strict
#print axioms Kasumi.Impact.Film.Release.Second.fan_contribution
