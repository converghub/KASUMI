import ImpactReleaseLawChart
import ImpactSecondWet

/-! The reflected fan has a volume source and no surface source.
The lip is insulating and the specific entropy agrees across both
axial edges. A zero rate on the collapsed section is immaterial. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge MeasureTheory
open Kasumi.Impact.Film.Second (Tile Law faceAt slice_off exposed_zero exposed_split side_integral)

variable (d : Setup) (a : Fluid) (u x t : ℝ) (b i : Bool) {q e : ℝ} {φ : Scalar}

def fanRate (z : X) := if t < z 0 then production d a u x t b i z else 0

def fanTile (e : ℝ) (l r : Line) : Tile :=
  Film.Second.cell t e l r b (entropyFlux d a u x t b i) (fanRate d a u x t b i) 0

theorem insulated (z : X) : entropyFlux d a u x t b i 2 (lip b z) = 0 := by
  rw [entropy_current,crossCurrent,transverse_mass]
  simp [branch,lip_eq]

theorem lip_zero (e : ℝ) (l r : Line) (φ : Scalar) :
    side t e l r (test φ (entropyFlux d a u x t b i)) 2 (if b then 0 else 1) = 0 := by
  rw [side_integral (b := b) (f := 0) (insulated d a u x t b i)]
  simp only [Pi.zero_apply,mul_zero,integral_zero]

theorem fan_law (hq : -a.P < q) (hn : q < 0) (he : t < e) (hp : ContDiff ℝ 1 φ) :
    Law φ b t e (left a u x t) (right a u x t q)
      (fanTile d a u x t b i e (left a u x t) (right a u x t q))
      (faceAt t e φ (left a u x t) (entropyFlux d a u x t b i))
      (faceAt t e φ (right a u x t q) (entropyFlux d a u x t b i)) 0 := by
  have ho := widening a u x t (e := e) hq hn
  have hr := regular_flux d a u x t b i (e := e) hq hn
  have hd (z : X) (hz : z ∈ region t e (left a u x t) (right a u x t q)) (ht : t < z 0) :
      divergence (entropyFlux d a u x t b i) z = fanRate d a u x t b i z := by
    rw [fanRate,if_pos ht]
    exact entropy_rate d a u x t b i ht (sound a u x t hq hz ht) hz.2.2.1
  refine ⟨ho,hr.work_integrable ho hp,?_,?_,fun _ _ => le_rfl,
    fun h => slice_off h _ _ _,fun h => slice_off h _ _ _,fun h => exposed_zero h _ _ _ _ _,?_⟩
  · refine Integrable.congr (hr.source_integrable ho hp) ?_
    filter_upwards [Apex.ae_region ho] with z hz
    exact congrArg (φ z * ·) (hd z hz.1 hz.2)
  · intro z hz
    change 0 ≤ fanRate d a u x t b i z
    unfold fanRate
    split
    · rename_i ht
      exact (production_positive d a u x t b i (sound a u x t hq hz ht) hz.2.2.1).le
    exact le_rfl
  have eqn := Apex.weak_source he ho hr hd hp
  rw [exposed_split t e _ _ b,lip_zero,mul_zero,sub_zero] at eqn
  simp only [fanTile,Film.Second.cell,Film.Second.supply,faceAt,Pi.zero_apply,add_zero]
  exact eqn

theorem axial_entropy (s : ℝ) (z : X) :
    through (entropyFlux d a u x t b i) s z =
      through (mass (branch d a u x t b i)) s z * wetEntropy a b z := by
  rw [entropy_current,through,through]
  simp +decide [crossCurrent]
  ring

theorem head_continuity (e : ℝ) (φ : Scalar) :
    faceAt t e φ (left a u x t) (entropyFlux d a u x t b i) -
    faceAt t e φ (left a u x t) (wetEntropyFlux d a u b i) = 0 := by
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  filter_upwards [Apex.ae_footprint t e] with p hp
  rw [through_test,through_test,axial_entropy,wet_entropy_through]
  have h := front d a u x t b i (z := location (left a u x t) p) hp rfl .density (left a u x t).s
  simp only [Channel.flow] at h
  rw [h]

theorem tail_continuity (e : ℝ) (φ : Scalar) (hq : -a.P < q) :
    faceAt t e φ (right a u x t q)
      (wetEntropyFlux d (Fan.terminal a q hq) (Fan.uStar a u q) b i) -
    faceAt t e φ (right a u x t q) (entropyFlux d a u x t b i) = 0 := by
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  filter_upwards [Apex.ae_footprint t e] with p hp
  rw [through_test,through_test,axial_entropy,wet_entropy_through,wet_entropy_scaled,
    wet_entropy_scaled,a.entropy_terminal hq]
  have h := rear d a u x t b i (z := location (right a u x t q) p) hq hp rfl
    .density (right a u x t q).s
  simp only [Channel.flow,tail] at h
  rw [h]

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.insulated
#print axioms Kasumi.Impact.Film.Release.Second.lip_zero
#print axioms Kasumi.Impact.Film.Release.Second.fan_law
#print axioms Kasumi.Impact.Film.Release.Second.axial_entropy
#print axioms Kasumi.Impact.Film.Release.Second.head_continuity
#print axioms Kasumi.Impact.Film.Release.Second.tail_continuity
