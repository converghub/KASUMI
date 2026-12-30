import ImpactLensExactDemand
import ImpactCylinderRimPhase

/-! Strict finite lower bound with overshoot. The noise window works simultaneously for all admissible normalized histories and all adaptive surveys. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

theorem finite_gap (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ N w, 0 < N → Relax.Admissible 1 w N →
      ∀ n (s : Survey (CappedView c p a b) n) R,
      globalRisk r f c v p T a b ε N w (fun y => surveyRun y s) R →
        penalty T N (w N)*dragFloor p*ε < R := by
  obtain ⟨δ,hδ,hd⟩ := line_window f v (hardDirection p) hr hb
  refine ⟨δ,hδ,fun ε hε N w hn hw n s R hF => ?_⟩
  let y := cappedScan r f c p T a b
  let d := sampledView v hp hb 0 0
  let D := visited y d s
  let x := (report r f c v T a b).drag
  obtain ⟨j,k,hk,hj⟩ := winner T N (w N)
  obtain ⟨t,ht,hu⟩ := room_on_route hp hε.1 hε.2 D
  have h (u : ℝ) (hk' : |u| = t) :
      |surveyRun y s j-k*(x+u*dragFloor p)| ≤ R := by
    obtain ⟨q,g,hq,hg⟩ := hd u (hk'.le.trans ht.2.le)
    let z := cappedScan q g c p T a b
    have he (i : Fin n) : |y (D i) - z (D i)| ≤ ε := by
      refine (path_error f v hr hb hq.admissible hg (D i)).trans ?_
      rw [hk']
      exact hu i
    have hm := hF q g hq (mimic y z d s) (mimic_error y z d s hε.1.le he) j
    have hc := hq.admissible
    dsimp only at hm
    rw [mimic_run,(solver_book g v hc.fixed hb hc.start
      (hc.duration.le.trans (min_le_left _ _)) hn hw).2,hj,hg] at hm
    simpa [x,physicalChannels,hardDirection,dragMode] using hm
  have htp := hε.1.trans ht.1
  refine (mul_lt_mul_of_pos_left ht.1 (mul_pos (penalty_pos T N (w N)) (drag_floor_pos hp))).trans_le ?_
  rw [←hk]
  exact opposite x (surveyRun y s j) k htp.le (drag_floor_pos hp).le
    (h t (abs_of_pos htp)) (h (-t) (by rw [abs_neg,abs_of_pos htp]))

theorem insufficient (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ N w, 0 < N → Relax.Admissible 1 w N →
      ∀ n (s : Survey (CappedView c p a b) n),
      globalRisk r f c v p T a b ε N w (fun y => surveyRun y s)
        (demand p (penalty T N (w N))*ε) → 5 ≤ n := by
  obtain ⟨δ,hδ,hd⟩ := dimension_gap f v hp hr hb
  have hF := demand_pos hp (1/dissipated T)
  refine ⟨δ/_,div_pos hδ hF,fun ε hε N w hn hw n s hF' => ?_⟩
  by_contra! hm
  have hl := hd ε hε.1.le N w n s _ hm hF'
  have hu := (lt_div_iff₀' hF).mp hε.2
  have hK : demand p (penalty T N (w N)) ≤ demand p (1/dissipated T) :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_right (penalty_bound hr.start hn (hw.2 N le_rfl))
      (drag_floor_pos hp).le)
  exact (not_lt.mpr hl) ((mul_le_mul_of_nonneg_right hK hε.1.le).trans_lt hu)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.finite_gap
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.insufficient
