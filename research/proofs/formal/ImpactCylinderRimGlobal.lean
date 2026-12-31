import ImpactCylinderRimIdealCost
import ImpactCylinderRimDirection

/-! Exact local deterministic minimax risk for eight terms across all
smooth globally bounded chamber widths. The lower bound allows all
view frames and subbands. The upper bound uses a countable sequence. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {p T a b : ℝ}

theorem global_lower (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w F R,
      globalRisk r f c v p T a b ε N w F R → globalFloor p*ε ≤ R := by
  obtain ⟨z,j,hj,hz⟩ := global_direction c a b hp
  obtain ⟨δ,hδ,hd⟩ := line_window f v z hr hb
  refine ⟨δ,hδ,fun ε hε N w F R hF => ?_⟩
  let y := cappedScan r f c p T a b
  let x := physicalChannels (report r f c v T a b)
  let i := j.castLE (by decide : 5 ≤ 8)
  have h (t : ℝ) (ht : |t| = ε) : |F y i - (x j + t*globalFloor p)| ≤ R := by
    obtain ⟨q,g,hq,hg⟩ := hd t (ht.le.trans hε.2)
    have hk := hF q g hq y (fun d =>
      (capped_shift f v hr hb hq.admissible hg d (hz d)).trans ht.le) i
    have he : solveBook q g c v T a b N w i = x j + t*globalFloor p := by
      unfold i
      rw [initial_five,hg,Pi.add_apply,Pi.smul_apply,hj,smul_eq_mul]
    rwa [he] at hk
  have hp' := (abs_le.mp (h ε (abs_of_nonneg hε.1))).1
  have hn := (abs_le.mp (h (-ε) (by rw [abs_neg,abs_of_nonneg hε.1]))).2
  linarith

theorem capped_minimax (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w,
      0 < N → Relax.Admissible 1 w N → implicitUnit T N ≤ |w N| →
      globalRisk r f c v p T a b ε N w (limitBook v hp hb T N (w N)) (globalFloor p*ε) ∧
      ∀ F R, globalRisk r f c v p T a b ε N w F R → globalFloor p*ε ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := global_lower f v hp hr hb
  exact ⟨δ,hδ,fun ε hε N w hn hw hs =>
    ⟨global_upper f v hp hb hε.1 hn hw hs,hd ε hε N w⟩⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.global_lower
#print axioms Kasumi.Impact.Atlas.Cylinder.capped_minimax
