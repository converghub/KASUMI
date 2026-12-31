import ImpactGridBoxPreparedSpec
import ImpactGridBoxSignal

/-!
The seven scalar readings use the shared preparation. Each reading is
either a fixed rational point at every precision or transcendental over
the rationals. Both alternatives allow exact threshold comparison.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

structure Request where
  T : ℚ
  U : ℚ
  C : ℚ
  ν : ℚ
  k : ℚ
  grid : Grid
  positive : 0 < T
  bounded : T ≤ 100

inductive Reading where
  | cut | exact | gain | speed | damping | net | probe
  deriving DecidableEq

def enclosure (r : Request) (o : Reading) (p : ℕ) : Box :=
  let a := assemble p r.T r.grid r.positive
  match o with
  | .cut => a.factors.cut
  | .exact => a.factors.exact
  | .gain => a.factors.gain
  | .speed => a.factors.speed
  | .damping => a.factors.damping
  | .net => a.factors.net
  | .probe => a.forward r.U r.C r.ν r.k

noncomputable def reading (r : Request) (o : Reading) : ℝ :=
  let d := r.grid
  let h := meshStep r.T d.n
  match o with
  | .cut => cut h
  | .exact => exactGain h d.n
  | .gain => gain h d.n d.j
  | .speed => speed h d.n
  | .damping => damping h d.n d.j
  | .net => net h d.n d.j
  | .probe => SurveyApp.forwardIncrements r.T r.U r.C r.ν r.k d

theorem reading_holds (r : Request) (o : Reading) (p : ℕ) :
    Holds (enclosure r o p) (reading r o) := by
  have h := weights_cover p r.positive r.bounded r.grid
  cases o <;> simp only [enclosure,assemble_factors p r.positive r.bounded,
    assemble_forward,reading]
  · exact h.cut
  · exact h.exact
  · exact h.gain
  · exact h.speed
  · exact h.damping
  · exact h.net
  exact deploy p r.positive r.bounded _ _ _ _ _

theorem reading_width (r : Request) (o : Reading) {ε : ℚ} (hε : 0 < ε)
    (hp : requiredBits ε r.T r.U r.grid ≤ p) :
    width (enclosure r o p) ≤ ε := by
  obtain ⟨h₁,h₂,h₃⟩ := schedule_spec hε r.positive hp
  have h := uniform_mono (factor_control h₁ r.positive r.bounded r.grid) h₂
  cases o <;> simp only [enclosure,assemble_factors p r.positive r.bounded,assemble_forward]
  · exact h.cut
  · exact h.exact
  · exact h.gain
  · exact h.speed
  · exact h.damping
  · exact h.net
  exact (signal_control h₁ r.positive r.bounded r.grid r.U r.C r.ν r.k).trans h₃

theorem reading_cases (r : Request) (o : Reading) :
    Transcendental ℚ (reading r o) ∨ ∃ q, ∀ p, enclosure r o p = point q := by
  have h := mesh_separated r.positive r.grid
  cases o
  · exact Or.inl h.cut
  · exact Or.inl h.exact
  · rcases Nat.eq_zero_or_pos r.grid.j with hj|hj
    · right
      refine ⟨0,fun p => ?_⟩
      simp only [enclosure,assemble_factors p r.positive r.bounded,weights,frozen_gain _ _ _ hj]
    exact Or.inl (h.gain hj)
  · exact Or.inl h.speed
  · exact Or.inl h.damping
  · exact Or.inl h.net
  by_cases hu : r.U = 0
  · right
    refine ⟨-drainSum r.T r.C r.ν r.k r.grid,fun p => ?_⟩
    simp only [enclosure,assemble_forward,hu,zero_total]
  exact Or.inl ((forward_transcendental r.positive r.U r.C r.ν r.k r.grid).mpr hu)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.reading_holds
#print axioms Kasumi.Impact.Port.GridBox.reading_width
#print axioms Kasumi.Impact.Port.GridBox.reading_cases
