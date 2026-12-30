import ImpactLensExactTemplate
import ImpactCylinderRimHistory

/-! Physical flux readings on the five templates. The exact inverse and uniform error upper bound require no interior assumption on flow parameters. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

def readings (h : legal t) (hp : 0 < p) (r : Rig) (f : Profile) (c : Arc)
    (v : Vec) (T a b : ℝ) (i : Fin 5) :=
  thermalRead (layout (shape h) hp i) r f c v T a b

def recover (t : Template) (p T : ℝ) (N : ℕ) (s : ℝ) (y : Channels) :=
  liftHeat T N s (solution (embed (geometry t)) p y)

theorem exposed (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    readings h hp r f c v T a b =
      lensDesign c (layout (shape h) hp) (physicalChannels (report r f c v T a b)) := by
  funext i
  rw [readings,shape_response f v _ hD hb hT ht]
  rfl

theorem calibrated (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    readings h hp r f c v T a b =
      simulate (embed (geometry t)) p (physicalChannels (report r f c v T a b)) := by
  rw [exposed h f v hp hD hb hT ht,forward,shape_modes]

theorem exact_eight (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) (hw : Relax.Admissible 1 w N) :
    recover t p T N (w N) (readings h hp r f c v T a b) = solveBook r f c v T a b N w := by
  rw [recover,exposed h f v hp hD hb hT ht,←shape_modes h,decode _ hp (shape_det h),
    (solver_book f v hD hb hT ht hn hw).2]

theorem exact_stopped (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) :
    recover t p T N (unitStop T N N) (readings h hp r f c v T a b) =
      allocation r f c v T a b N := by
  rw [exact_eight h f v hp hD hb hT ht hn (normalized_stop hT hn).1,stopped_book]

theorem controlled (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    (hs : implicitUnit T N ≤ |w N|) (y : Channels)
    (hy : ∀ i, |y i - readings h hp r f c v T a b i| ≤ ε) :
    ∀ i, |recover t p T N (w N) y i - solveBook r f c v T a b N w i| ≤
      amplification (modes (shape h)) p*ε := by
  rw [recover,←shape_modes h,(solver_book f v hD hb hT ht hn hw).2]
  rw [exposed h f v hp hD hb hT ht,forward] at hy
  exact (lift_distance hT hn hs (hw.2 N le_rfl) _ _).mpr
    (error _ hp (shape_det h) _ _ hy)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.exposed
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.calibrated
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.exact_eight
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.exact_stopped
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.controlled
