import ImpactOpticsSearch

/-! Certified examples including an aperture within one part in a billion of the theoretical lower limit. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

open Design (Grid)
open Filter


set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem rough : passes 5 (4789/1000) := by decide +kernel
theorem narrow : passes 12 (449942/100000) := by decide +kernel
theorem fine : passes 16 (449797/100000) := by decide +kernel
theorem very_fine : passes 34 (44977765767/10000000000) := by decide +kernel

theorem cutoff :
    2497776576/1000000000 ≤ 2/contrast-2 ∧ 2/contrast-2 < 2497776577/1000000000 := by
  have he : ¬ LensExact.accepted (2497776576/1000000000) := by decide +kernel
  have hl := not_lt.mp (mt (LensExact.permission _).mpr he)
  obtain ⟨hn,hs⟩ := (pass_iff _ _).mp very_fine
  have hu := strict hn hs
  push_cast at hu hl
  exact ⟨hl,by linarith only [hu]⟩

theorem validated {w : ℚ} (hn : passes n (w+2)) (hp : 0 < (w:ℝ)) (hb : Band c a b) :
    ∃ h : Fits n, ∀ ε, Simultaneous r f c v w T a b ε
      (synthesize T ∘ reconstruct v h hp hb) (globalFloor w*ε) := by
  obtain ⟨hl,hs⟩ := (pass_iff _ _).mp hn
  have hR := strict hl hs
  push_cast at hR hs
  refine ⟨hl,fun ε => ?_⟩
  rw [←price hp,max_eq_left hR.le]
  simpa only [max_self] using simultaneous_five (r:=r) (T:=T) (ε:=ε) f v hp hb hl hs

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.rough
#print axioms Kasumi.Impact.Port.Optics.narrow
#print axioms Kasumi.Impact.Port.Optics.fine
#print axioms Kasumi.Impact.Port.Optics.very_fine
#print axioms Kasumi.Impact.Port.Optics.cutoff
#print axioms Kasumi.Impact.Port.Optics.validated
