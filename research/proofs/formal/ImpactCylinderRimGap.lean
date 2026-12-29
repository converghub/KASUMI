import ImpactCylinderRimMimic

/-! Strict finite lower bound. The quantifiers allow the rule, its number
of observations and its decoder to depend on the noise level. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {p T a b : ℝ}

theorem adaptive_gap (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ N w n (s : Survey (CappedView c p a b) n) R,
      globalRisk r f c v p T a b ε N w (fun y => surveyRun y s) R → dragFloor p*ε < R := by
  obtain ⟨δ,hδ,hd⟩ := line_window f v (hardDirection p) hr hb
  refine ⟨δ,hδ,fun ε hε N w n s R hF => ?_⟩
  let y := cappedScan r f c p T a b
  let d := sampledView v hp hb 0 0
  let D := visited y d s
  let x := (report r f c v T a b).drag
  obtain ⟨t,ht,hu⟩ := room_on_route hp hε.1 hε.2 D
  have h (u : ℝ) (hk : |u| = t) :
      |surveyRun y s 1 - (x+u*dragFloor p)| ≤ R := by
    obtain ⟨q,g,hq,hg⟩ := hd u (hk.le.trans ht.2.le)
    let z := cappedScan q g c p T a b
    have he (i : Fin n) : |y (D i) - z (D i)| ≤ ε := by
      refine (path_error f v hr hb hq.admissible hg (D i)).trans ?_
      rw [hk]
      exact hu i
    have hm := hF q g hq (mimic y z d s) (mimic_error y z d s hε.1.le he) 1
    have hh : solveBook q g c v T a b N w 1 = x + u*dragFloor p := by
      change (report q g c v T a b).drag = _
      simpa [x,physicalChannels,hardDirection,dragMode] using congrFun hg 1
    dsimp only at hm
    rwa [mimic_run,hh] at hm
  have htp := hε.1.trans ht.1
  have hp' := (abs_le.mp (h t (abs_of_pos htp))).1
  have hn := (abs_le.mp (h (-t) (by rw [abs_neg,abs_of_pos htp]))).2
  linarith only [hp',hn,mul_lt_mul_of_pos_left ht.1 (drag_floor_pos hp)]

theorem width_threshold (hp : 0 < p) :
    dragFloor p < 1+2/p ↔ 2/contrast-2 < p := by
  rw [dragFloor,mul_comm p contrast,← div_div,
    show 1+2/p = (p+2)/p by field_simp,div_lt_div_iff_of_pos_right hp]
  constructor <;> intro h <;> linarith

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.adaptive_gap
#print axioms Kasumi.Impact.Atlas.Cylinder.width_threshold
