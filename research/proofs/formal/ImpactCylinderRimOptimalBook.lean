import ImpactCylinderRimCouple

/-! The joint eight-term minimax radius with exact solver calibration
available to the competing estimator. The proposed estimate ignores this
extra datum. It uses only five flux differences and the known terminal
factor of the normalized scheme. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


def solverRisk (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ)
    (N : ℕ) (w : ℕ → ℝ) (F : ℝ → (View c p a b → ℝ) → EightVector) (R : ℝ) :=
  ∀ q g, Alternative r f c v T q g → ∀ y : View c p a b → ℝ,
    (∀ d, |y d - scan q g c p T a b d| ≤ ε) →
      ∀ i, |F (amplitude q a b) y i - solveBook q g c v T a b N w i| ≤ R

variable {r c} {p T a b ε : ℝ} {N : ℕ} {w : ℕ → ℝ}

def estimateBook (hp : 0 < p) (hb : Band c a b) (T : ℝ) (N : ℕ) (s : ℝ) (y : View c p a b → ℝ) :=
  liftHeat T N s (fromFive v hp hb y)

theorem solver_upper (hp : 0 < p) (hl : 8612/1007 ≤ p) (hb : Band c a b) (hε : 0 ≤ ε)
    (hn : 0 < N) (hw : Relax.Admissible 1 w N) (hs : implicitUnit T N ≤ |w N|) :
    solverRisk r f c v p T a b ε N w (fun _ => estimateBook v hp hb T N (w N)) ((1+2/p)*ε) := by
  intro q g hq y hy
  have hh := hq.admissible
  rw [(solver_book g v hh.fixed hb hh.start (hh.duration.le.trans (min_le_left _ _)) hn hw).2]
  exact (lift_distance hh.start hn hs (hw.2 N le_rfl) _ _).mpr
    (joint_upper f v hp hl hb hε q g hq y hy)

theorem solver_lower (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w F R,
      solverRisk r f c v p T a b ε N w F R → (1+2/p)*ε ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := exchange_window f v p hr hb
  refine ⟨δ,hδ,fun ε hε N w F R hF => ?_⟩
  let answer := F (amplitude r a b) (scan r f c p T a b) 0
  have h (t : ℝ) (ht : |t| = ε) :
      |answer - ((report r f c v T a b).front + t*(1+2/p))| ≤ R := by
    obtain ⟨q,g,hq,hg⟩ := hd t (ht.le.trans hε.2)
    have hk := hF q g hq (scan r f c p T a b) (fun d =>
      (scan_difference f v hp hr hb hq.admissible hg d).trans ht.le) 0
    have he : solveBook q g c v T a b N w 0 =
        (report r f c v T a b).front + t*(1+2/p) := congrFun hg 0
    rw [exchange_amplitude f v hr hb hq.admissible hg,he] at hk
    exact hk
  have hp' := (abs_le.mp (h ε (abs_of_nonneg hε.1))).1
  have hn := (abs_le.mp (h (-ε) (by rw [abs_neg,abs_of_nonneg hε.1]))).2
  linarith

theorem optimal_eight (hp : 0 < p) (hl : 8612/1007 ≤ p) (hr : InteriorRun r c T)
    (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w,
      0 < N → Relax.Admissible 1 w N → implicitUnit T N ≤ |w N| →
      solverRisk r f c v p T a b ε N w (fun _ => estimateBook v hp hb T N (w N)) ((1+2/p)*ε) ∧
      ∀ F R, solverRisk r f c v p T a b ε N w F R → (1+2/p)*ε ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := solver_lower f v hp hr hb
  exact ⟨δ,hδ,fun ε hε N w hn hw hs =>
    ⟨solver_upper f v hp hl hb hε.1 hn hw hs,hd ε hε N w⟩⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.solver_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.solver_lower
#print axioms Kasumi.Impact.Atlas.Cylinder.optimal_eight
