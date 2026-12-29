import ImpactRimEntropyInsulated

/-! On either conducting layer the entropy current is the convective
current of the advected caloric label plus the transverse Fourier flux
divided by the local temperature. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (d : Rail.Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (h : Scalar)

def conductingCurrent :=
  let B := Rail.body d a u J b i
  Film.crossCurrent B (fun z => Rail.entropy a (h z)) (fun z => B.q z 1 / (temperature a * h z))

theorem conducting_smooth (hc : ContDiff ℝ 1 h) (hp : ∀ z, 0 < h z) (k : Slot) :
    ContDiff ℝ 1 (conductingCurrent d a u J b i h k) := by
  have hs : ContDiff ℝ 1 (fun z => Rail.entropy a (h z)) :=
    contDiff_const.div hc (fun z => (hp z).ne')
  refine ((Rail.mass_smooth d a u J b i k).mul hs).add ?_
  by_cases he : k = 2
  · simp only [he,if_true]
    exact ((contDiff_const (c := a.ρ)).mul (Rail.exported_smooth d b i)).div
      (contDiff_const.mul hc) (fun z => (mul_pos (temperature_pos a) (hp z)).ne')
  simp only [if_neg he]
  exact contDiff_const

variable (r : Rig) (f : Profile) (c : Arc) (j : Bool) (x : X)

theorem layer_flux :
    entropyCurrent r c i (layers r b j) =
      conductingCurrent r.d (Rail.phase r b j) (Rail.speed r j) (Rail.stretchJ r j)
        b i (Rail.factor i) := by
  funext k z
  let B := (layers r b j).phase i
  have hq : Fin.cases 0 (B.q z) k = if k = 2 then B.q z 1 else 0 := by
    fin_cases k <;> rfl
  simp only [entropyCurrent,layer_entropy,conductingCurrent,Film.crossCurrent]
  change _ + Fin.cases 0 (B.q z) k / B.θ z = _
  rw [hq,ite_div,zero_div]
  rfl

theorem layer_guarded :
    continuedCurrent r c i (layers r b j) =
      conductingCurrent r.d (Rail.phase r b j) (Rail.speed r j) (Rail.stretchJ r j)
        b i (guardFactor i) := by
  funext k z
  let m := layers r b j
  let B := m.phase i
  let A := Rail.phase r b j
  obtain ⟨hg,hl⟩ := layer_data r c b i j z
  have hr : m.resistance 0 false true ≠ 0 := (half_pos A.density).ne'
  have he : guardedLabel i m z = guardFactor i z := if_neg hr
  have ht : referenceTemp r c i m z = temperature A := by
    rw [referenceTemp,show entropyEOS r c m = A.g from hg]
    rfl
  have ht' : B.θ z + referenceTemp r c i m z * (guardedLabel i m z - thermalLabel i m z) =
      temperature A * guardFactor i z := by
    rw [ht,he,show thermalLabel i m z = Rail.factor i z from hl]
    change temperature A * Rail.factor i z + _ = _
    ring
  have hs : specific (entropyEOS r c m) B z / guardedLabel i m z =
      Rail.entropy A (guardFactor i z) := by
    rw [specific,show entropyEOS r c m = A.g from hg,he,Rail.entropy,mul_comm]
    rfl
  have hq : Fin.cases 0 (B.q z) k = if k = 2 then B.q z 1 else 0 := by
    fin_cases k <;> rfl
  change mass B k z * (specific (entropyEOS r c m) B z / guardedLabel i m z) +
    Fin.cases 0 (B.q z) k / (B.θ z + referenceTemp r c i m z *
      (guardedLabel i m z - thermalLabel i m z)) = _
  rw [hs,ht',hq,ite_div,zero_div]
  rfl

theorem entropy_smooth : Smooth (mesh r f c) (continuedCurrent r c i) := by
  refine extend r f c (P := fun m => ∀ k, ContDiff ℝ 1 (continuedCurrent r c i m k))
    (Rail.regions r f (fun l => ?_) (fun t l => ?_)) (fun l => ?_)
  · rw [(air_current f r c i l).1]
    exact cold_smooth _ _ _ _
  · rw [layer_guarded]
    exact conducting_smooth _ _ _ _ _ _ _ (guard_smooth i) (guard_positive i)
  dsimp only
  rw [(liquid_current f r c i l).1]
  exact cold_smooth _ _ _ _

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.conducting_smooth
#print axioms Kasumi.Impact.Atlas.Rim.layer_flux
#print axioms Kasumi.Impact.Atlas.Rim.layer_guarded
#print axioms Kasumi.Impact.Atlas.Rim.entropy_smooth
