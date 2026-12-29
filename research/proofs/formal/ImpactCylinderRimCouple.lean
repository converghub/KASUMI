import ImpactCylinderRimDual

/-! The lifting preserves the joint sup distance if the iteration has
retained at least the implicit terminal kinetic energy. The shock–slip
exchange mode also preserves the entire normalized solver experiment. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {T a b s ε : ℝ} {N : ℕ} {w : ℕ → ℝ}

theorem lift_distance (hT : 0 < T) (hn : 0 < N)
    (hs : implicitUnit T N ≤ |s|) (hs' : |s| ≤ 1) (x y : Channels) :
    (∀ i, |liftHeat T N s x i - liftHeat T N s y i| ≤ ε) ↔ ∀ i, |x i - y i| ≤ ε := by
  constructor
  · intro h i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    exact h 4
  intro h i
  have hd (d : ℝ) (hd : |d| ≤ 1) : |d*x 1-d*y 1| ≤ ε := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans (h 1)
  have he := (ratio_contract hT hn hs hs').2
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 1
  · exact hd (timeGain T N) ((le_add_of_nonneg_right (abs_nonneg _)).trans he)
  exact hd (solveGain T N s) ((le_add_of_nonneg_left (abs_nonneg _)).trans he)

theorem amplitude_law (c : Arc) (hD : r.D = 0) (h : a < b) (hT : 0 < T) :
    (report r f c v T a b).drag = dissipated T * amplitude r a b ^ 2 := by
  rw [show (report r f c v T a b).drag = _ from drag_exact f v c hD h hT,dissipated]
  unfold Relax.decay
  ring

theorem same_amplitude (hr : InteriorRun r c T) (hb : Band c a b)
    {q : Rig} {g : Profile} (hq : InteriorRun q c T)
    (he : (report q g c v T a b).drag = (report r f c v T a b).drag) :
    amplitude q a b = amplitude r a b := by
  rw [amplitude_law g v c hq.fixed hb.ordered hq.start,amplitude_law f v c hr.fixed hb.ordered hr.start]
    at he
  have h := mul_left_cancel₀ (dissipated_pos hr.start).ne' he
  exact (sq_eq_sq₀ (amplitude_positive q hb.ordered).le (amplitude_positive r hb.ordered).le).mp h

theorem exchange_amplitude (hr : InteriorRun r c T) (hb : Band c a b)
    {q : Rig} {g : Profile} (hq : InteriorRun q c T) {t p : ℝ}
    (he : physicalChannels (report q g c v T a b) =
      physicalChannels (report r f c v T a b) + t • exchangeMode p) :
    amplitude q a b = amplitude r a b := by
  apply same_amplitude f v hr hb (g:=g) hq
  simpa [physicalChannels,exchangeMode] using congrFun he 1

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.lift_distance
#print axioms Kasumi.Impact.Atlas.Cylinder.amplitude_law
#print axioms Kasumi.Impact.Atlas.Cylinder.same_amplitude
#print axioms Kasumi.Impact.Atlas.Cylinder.exchange_amplitude
