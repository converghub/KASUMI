import ImpactCylinderRimSlack

/-! For adaptive instruments the noisy answers are fixed on the actual
path of the central state. Off this path one may give the exact answers
of the displaced state. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


open scoped Classical

variable {r c} {p T a b ε : ℝ} {n : ℕ}

def mimic {Q : Type} (F G : Q → ℝ) (d : Q) (s : Survey Q n) (q : Q) :=
  if ∃ i, visited F d s i = q then F q else G q

theorem mimic_run {Q : Type} (F G : Q → ℝ) (d : Q) (s : Survey Q n) :
    surveyRun (mimic F G d s) s = surveyRun F s := by
  apply Eq.symm
  exact common_answers _ _ d s fun i => by simp [mimic,show ∃ j, visited F d s j = visited F d s i
    from ⟨i,rfl⟩]

theorem mimic_error {Q : Type} (F G : Q → ℝ) (d : Q) (s : Survey Q n) (hε : 0 ≤ ε)
    (h : ∀ i, |F (visited F d s i) - G (visited F d s i)| ≤ ε) (q : Q) :
    |mimic F G d s q - G q| ≤ ε := by
  unfold mimic
  split
  · rename_i he
    obtain ⟨i,rfl⟩ := he
    exact h i
  simpa using hε

theorem path_error (hr : InteriorRun r c T) (hb : Band c a b)
    {q : Rig} {g : Profile} (hq : InteriorRun q c T) {t : ℝ}
    (he : physicalChannels (report q g c v T a b) =
      physicalChannels (report r f c v T a b) + t • hardDirection p) (d : CappedView c p a b) :
    |cappedScan r f c p T a b d - cappedScan q g c p T a b d| ≤
      |t| * |lensForm c d.val.chamber (hardDirection p)| := by
  have h : (d.val.high-d.val.low)/(b-a) ∈ Icc (0:ℝ) 1 := by
    have hh := sub_pos.mpr hb.ordered
    exact ⟨div_nonneg (sub_nonneg.mpr d.val.interval.ordered.le) hh.le,(div_le_one hh).mpr d.val.size⟩
  rw [cappedScan,cappedScan,scan_law f v hr hb d.val,scan_law g v hq hb d.val,he,
    map_add,map_smul,smul_eq_mul,mul_add,sub_add_cancel_left,abs_neg,abs_mul,abs_mul,abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h.2

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.mimic_run
#print axioms Kasumi.Impact.Atlas.Cylinder.mimic_error
#print axioms Kasumi.Impact.Atlas.Cylinder.path_error
