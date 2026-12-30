import ImpactLensExactEnvelope

/-! Executable rational tests for shared optimal probes. A success certifies every solver and mesh immediately. If any finite adaptive survey can serve every history at the sharp risk, all sufficiently fine certificate tests succeed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

def sharedDesign (q u : ℚ) (m : ℕ) : Option ℕ :=
  if 0 < q ∧ 0 < u ∧ 0 < m then design (reserve q u m) else none

variable {q u : ℚ} {m i : ℕ}

theorem accepted_width (he : sharedDesign q u m = some i) :
    0 < (q:ℝ) ∧ 0 < (u:ℝ) ∧ 0 < m ∧ legal (trial i) ∧
    (clearance (trial i) : ℝ) ≤ aperture q (worst u) := by
  rw [sharedDesign] at he
  split at he
  · next h =>
    have hq : 0 < (q:ℝ) := by exact_mod_cast h.1
    have hu : 0 < (u:ℝ) := by exact_mod_cast h.2.1
    obtain ⟨⟨hl,hc⟩,_⟩ := (selected _ _).mp he
    exact ⟨hq,hu,h.2.2,hl,(Rat.cast_le.mpr hc).trans (conservative _ _ hq hu h.2.2)⟩
  contradiction

theorem certified (he : sharedDesign q u m = some i)
    (hr : InteriorRun r c (u:ℝ)) (hb : Band c a b) :
    ∃ j : legal (trial i), ∃ hq : 0 < (q:ℝ), common j hq r f v (u:ℝ) hb := by
  obtain ⟨hq,_,_,j,hj⟩ := accepted_width he
  exact ⟨j,hq,common_upper j f v hq hr hb hj⟩

theorem shared_complete (hq : 0 < (q:ℝ)) (hu : 0 < (u:ℝ)) :
    (∀ᶠ m in atTop, sharedDesign q u m ≠ none) ↔
      2/contrast-2 < aperture q (worst u) := by
  constructor
  · intro hm
    obtain ⟨n,hn⟩ := hm.exists
    cases he : sharedDesign q u n with
    | none => exact (hn he).elim
    | some i =>
      obtain ⟨_,_,_,j,hj⟩ := accepted_width he
      exact (strict_limit j).trans_le hj
  intro hl
  filter_upwards [eventually_gt_atTop 0,(reserve_limit q u hu).eventually_const_lt hl] with n hn he
  have h : 0 < q ∧ 0 < u ∧ 0 < n := ⟨by exact_mod_cast hq,by exact_mod_cast hu,hn⟩
  rw [sharedDesign,if_pos h,ne_eq,rejected,not_le]
  exact he

theorem shared_equivalence (hq : 0 < (q:ℝ)) (hr : InteriorRun r c (u:ℝ)) (hb : Band c a b) :
    (∀ᶠ m in atTop, sharedDesign q u m ≠ none) ↔
      ∃ i, ∃ j : legal (trial i), common j hq r f v (u:ℝ) hb := by
  rw [shared_complete hq hr.start,common_iff f v hq hr hb]

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.accepted_width
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.certified
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.shared_complete
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.shared_equivalence
