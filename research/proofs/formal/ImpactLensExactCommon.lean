import ImpactLensExactPhase
import ImpactLensExactHorizon

/-! One static geometry across all step counts and all normalized histories. Each decoder uses only the terminal value and the mesh. The common-width criterion is necessary even if the survey may adapt to a supplied history. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

def common (h : legal t) (hp : 0 < p) (r : Rig) (f : Profile) (v : Vec) (T : ℝ)
    (hb : Band c a b) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w, 0 < N → Relax.Admissible 1 w N →
    globalRisk r f c v p T a b ε N w
      (fun y => surveyRun y (instrument h v hp hb T N (w N))) ((1+2/p)*ε) ∧
    ∀ F R, globalRisk r f c v p T a b ε N w F R → (1+2/p)*ε ≤ R

theorem fit_all (h : legal t) (hp : 0 < p) (hT : 0 < T)
    (hf : (clearance t : ℝ) ≤ aperture p (worst T))
    (hn : 0 < N) (hw : Relax.Admissible 1 w N) :
    price t p (penalty T N (w N)) = 1+2/p := by
  have ha : (clearance t : ℝ) ≤ aperture p (penalty T N (w N)) := by
    refine hf.trans (sub_le_sub ?_ le_rfl)
    exact div_le_div_of_nonneg_left (by positivity) (penalty_pos _ _ _) (worst_bound hT hn (hw.2 N le_rfl))
  have hd := (threshold_shift hp (penalty_pos T N (w N))).mpr ((strict_limit h).trans_le ha)
  rw [priced h hp (unit_le T N (w N)) ha,demand_eq hp (unit_le T N (w N)),max_eq_left hd.le]

theorem common_upper (hr : InteriorRun r c T) (hb : Band c a b)
    (hf : (clearance t : ℝ) ≤ aperture p (worst T)) : common h hp r f v T hb := by
  obtain ⟨δ,hδ,hd⟩ := global_lower f v hp hr hb
  refine ⟨δ,hδ,fun ε hε N w hn hw => ⟨?_,?_⟩⟩
  · rw [←fit_all h hp hr.start hf hn hw]
    exact survey_bound h f v hp hb hn hw
  exact fun F R hF => (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1).trans
    (hd ε hε N w F R hF)

theorem common_iff (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    (∃ i, ∃ j : legal (trial i), common j hp r f v T hb) ↔
      2/contrast-2 < aperture p (worst T) := by
  constructor
  · rintro ⟨i,j,δ,hδ,ha⟩
    obtain ⟨z,hz,hd⟩ := finite_gap f v hp hr hb
    let u := min δ (z/2)
    have hu : 0 < u := lt_min hδ (half_pos hz)
    have hb' := (ha u ⟨hu.le,min_le_left _ _⟩ 1 deadStop Nat.one_pos (deadStop_valid 1)).1
    have he := hd u ⟨hu,(min_le_right _ _).trans_lt (half_lt_self hz)⟩ 1 deadStop
      Nat.one_pos (deadStop_valid 1) 5 (instrument j v hp hb T 1 (deadStop 1)) _ hb'
    rw [←worst_exact hr.start]
    exact (threshold_shift hp (penalty_pos _ _ _)).mp ((mul_lt_mul_iff_of_pos_right hu).mp he)
  intro hh
  obtain ⟨i,j,hj⟩ := (search_limit _ hh).exists
  exact ⟨i,j,common_upper j f v hp hr hb hj.le⟩

theorem common_phase (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ n,
      (∀ N w, 0 < N → Relax.Admissible 1 w N →
        ∃ s : Survey (CappedView c p a b) n, globalRisk r f c v p T a b ε N w
          (fun y => surveyRun y s) (demand p (penalty T N (w N))*ε)) ↔
        (∃ i, ∃ j : legal (trial i), common j hp r f v T hb) ∧ 5 ≤ n := by
  obtain ⟨δ,hδ,hd⟩ := finite_all_paths f v hp hr hb
  refine ⟨δ,hδ,fun ε hε n => ?_⟩
  rw [common_iff f v hp hr hb]
  constructor
  · intro hh
    rw [←worst_exact hr.start]
    exact (hd ε hε 1 deadStop Nat.one_pos (deadStop_valid 1) n).mp
      (hh 1 deadStop Nat.one_pos (deadStop_valid 1))
  rintro ⟨hl,hn⟩ N w hN hw
  apply (hd ε hε N w hN hw n).mpr
  refine ⟨hl.trans_le (sub_le_sub ?_ le_rfl),hn⟩
  exact div_le_div_of_nonneg_left (by positivity) (penalty_pos _ _ _)
    (worst_bound hr.start hN (hw.2 N le_rfl))

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.fit_all
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.common_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.common_iff
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.common_phase
