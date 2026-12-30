import ImpactCylinderRimKnown

/-! With exact input amplitude, every normalized admissible stopping
history has the same joint minimax radius. No terminal sign or lag
hypothesis is required. Only the first five rows see measurement noise. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {p T a b ε : ℝ} {N : ℕ} {w : ℕ → ℝ}

theorem known_upper (hp : 0 < p) (hb : Band c a b) (hε : 0 ≤ ε)
    (hn : 0 < N) (hw : Relax.Admissible 1 w N) :
    solverRisk r f c v p T a b ε N w (knownBook v hp hb T N (w N)) ((1+2/p)*ε) := by
  intro q g hq y hy i
  have hh := hq.admissible
  have ht := hh.duration.le.trans (min_le_left _ _)
  by_cases hi : 5 ≤ i
  · rw [four_tail g v hp hb hh.fixed hh.start ht hn hw y i (.inr hi),sub_self,abs_zero]
    positivity
  rw [← exact_four g v hp hb hh.fixed hh.start ht hn hw]
  have h (k : Fin 5) :
      |fromFour v hp hb T (amplitude q a b) y k -
        fromFour v hp hb T (amplitude q a b) (scan q g c p T a b) k| ≤ (1+2/p)*ε :=
    calibrated_stability hp (fun j => hy (fourth v hp hb j)) k
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  all_goals exact False.elim (hi (by decide))

theorem optimal_four (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w, 0 < N → Relax.Admissible 1 w N →
      solverRisk r f c v p T a b ε N w (knownBook v hp hb T N (w N)) ((1+2/p)*ε) ∧
      ∀ F R, solverRisk r f c v p T a b ε N w F R → (1+2/p)*ε ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := solver_lower f v hp hr hb
  exact ⟨δ,hδ,fun ε hε N w hn hw => ⟨known_upper f v hp hb hε.1 hn hw,hd ε hε N w⟩⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.known_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.optimal_four
