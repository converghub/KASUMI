import ImpactCylinderRimCalibrated

/-! Four views suffice when the normalized solver amplitude is known.
This calibration also fixes the three numerical channels exactly. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {p T a b ε : ℝ} {N : ℕ} {w : ℕ → ℝ}

def fourth (hp : 0 < p) (hb : Band c a b) (i : Fin 4) : View c p a b where
  chamber := quartetLens p hp i
  frame := v
  low := a
  high := b
  interval := hb
  size := le_rfl
  seam := quartet_cap hp i 1

def fromFour (hp : 0 < p) (hb : Band c a b) (T u : ℝ) (y : View c p a b → ℝ) :=
  fixedHeat p (dissipated T * u^2) (y ∘ fourth v hp hb)

def knownBook (hp : 0 < p) (hb : Band c a b) (T : ℝ) (N : ℕ) (s u : ℝ) (y : View c p a b → ℝ) :=
  liftHeat T N s (fromFour v hp hb T u y)

theorem four_heat (hp : 0 < p) (hb : Band c a b) (hD : r.D = 0)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    fromFour v hp hb T (amplitude r a b) (scan r f c p T a b) =
      physicalChannels (report r f c v T a b) := by
  change fixedHeat p _ (fun k => thermalRead (quartetLens p hp k) r f c v T a b) = _
  rw [quartet_read f v hp hD hb hT ht,← amplitude_law f v c hD hb.ordered hT]
  exact calibrated_inverse _ hp

theorem exact_four (hp : 0 < p) (hb : Band c a b) (hD : r.D = 0) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) (hw : Relax.Admissible 1 w N) :
    knownBook v hp hb T N (w N) (amplitude r a b) (scan r f c p T a b) =
      solveBook r f c v T a b N w := by
  rw [knownBook,four_heat f v hp hb hD hT ht,(solver_book f v hD hb hT ht hn hw).2]

theorem invariant_drag (p D : ℝ) (x : Fin 4 → ℝ) :
    fixedHeat p D x 1 = D := by simp [fixedHeat,fixedWeights,fixedBias]

theorem four_tail (hp : 0 < p) (hb : Band c a b) (hD : r.D = 0) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    (y : View c p a b → ℝ) :
    ∀ k : Fin 8, k = 1 ∨ 5 ≤ k →
      knownBook v hp hb T N (w N) (amplitude r a b) y k = solveBook r f c v T a b N w k := by
  rw [← exact_four f v hp hb hD hT ht hn hw]
  intro k hk
  fin_cases k <;> norm_num [knownBook,liftHeat,fromFour,invariant_drag] at hk ⊢ <;> exact absurd hk (by decide)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.four_heat
#print axioms Kasumi.Impact.Atlas.Cylinder.exact_four
#print axioms Kasumi.Impact.Atlas.Cylinder.invariant_drag
#print axioms Kasumi.Impact.Atlas.Cylinder.four_tail
