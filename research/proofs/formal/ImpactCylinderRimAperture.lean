import ImpactCylinderRimTable

/-! Closed response of five half-width limited chambers for the same physical state. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


def compactMatrix (p : ℝ) (x : Channels) : Channels :=
  let t := rawTotal x
  ![t,t+p*(x 1+x 2+x 3+x 4),t+p*(x 1/4+22/35*x 3),
    t+p*(71/140*x 1+x 2/5+74/147*x 3),t+p*(71/140*x 1+46/105*x 2+22/35*x 3)]

variable {p : ℝ} (hp : 0 < p)

theorem compact_moments (k : Fin 5) :
    let g := compactLens p hp k
    sectionMoment g c driftZone = 2 + p*(lowMean k + highMean k) ∧
    sectionMoment g c (lossZone false) = 1/3 + p*lowSquare k ∧
    sectionMoment g c (lossZone true) = 7/3 + p*highSquare k ∧
    g.span 1 = 1+p*seamValue k := by
  dsimp only
  rw [zeroth_band,lower_band,upper_band]
  have h (n) := mask_integral hp k n 0 1 zero_le_one _ (bottom_piece k)
  have h' (n) := mask_integral hp k n 1 2 (by norm_num) _ (top_piece k)
  have h₀ := h 0
  have h₁ := h' 0
  have hg := (compactLens p hp k).smooth.continuous
  norm_num [lowMean_eq,highMean_eq] at h₀ h₁
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 1) (hg.intervalIntegrable 1 2),h₀,h₁,h 2,h' 2,lowSquare_eq,highSquare_eq]
  refine ⟨by ring,by norm_num,by norm_num,?_⟩
  simp only [compactLens,seamValue_eq]

theorem compact_row (k : Fin 5) (m : Balance.Ledger) :
    matrixRead (compactLens p hp k) c m = compactMatrix p (physicalChannels m) k := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := compact_moments c hp k
  rw [matrixRead,h₀,h₁,h₂,h₃]
  fin_cases k <;>
    simp [lowMean,highMean,lowSquare,highSquare,seamValue,compactMatrix,physicalChannels,rawTotal] <;> ring

variable {r c} {T a b : ℝ}

theorem capped_measure (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) :
    (fun k => thermalRead (compactLens p hp k) r f c v T a b) =
      compactMatrix p (physicalChannels (report r f c v T a b)) := by
  funext k
  rw [shape_response f v _ hD hb hT ht,compact_row]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.compact_moments
#print axioms Kasumi.Impact.Atlas.Cylinder.compact_row
#print axioms Kasumi.Impact.Atlas.Cylinder.capped_measure
