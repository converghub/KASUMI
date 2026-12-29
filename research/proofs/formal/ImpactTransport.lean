import ImpactIdentify
import ImpactBathFourier
import ImpactDilateFourier

/-! A common local thermal closure, including the fan. Only
the transverse conductivity is used. The same function of density,
temperature, dynamic viscosity and relative speed applies everywhere
in the liquid, with no front location in the formula. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (z : X)

def transverse (B : Body) (W : ℝ) :=
  ((B.μ z * d.α^2 + B.ρ z * W^2) * (sign b * y b z) + B.μ z * d.α * d.V) /
    (B.θ z / factor b z * (1 + sign b * y b z))

def relative := ((field d w b true z).v z 2 - (field d w b false z).v z 2) / 2

def waterLaw (a : Fluid) (B : Body) (W : ℝ) :=
  B.solid = false ∧ 0 < B.θ z ∧ 0 < effCv a b z ∧
  B.p z = (a.g.γ-1) * B.ρ z * (B.e z-a.g.q) - a.g.γ * a.g.pInf ∧
  B.e z = effCv a b z * B.θ z + a.g.pInf / B.ρ z + a.g.q ∧
  divergence (fun k r => mass B k r * effCv a b r) z = 0 ∧
  B.μ z = Release.viscosityLaw d B z ∧
  0 ≤ transverse d b z B W ∧
  (∀ j, B.q z j = -transverse d b z B W * dx 2 B.θ z * jointNormal j)

theorem wet_K (a : Fluid) (u : ℝ) (hy : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    transverse d b z (wet d a u b i) (drift d (z 0)) = conductivity d a b z := by
  simp only [transverse,wet,mul_div_cancel_right₀ _ (factor_pos b z hy).ne',conductivity,
    fluidRate,jointRate]
  ring

theorem fan_K (a : Fluid) (u x t : ℝ) (hy : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    transverse d b z (Release.branch d a u x t b i) (drift d (z 0)) =
      Release.transverseK d a u x t b z := by
  simp only [transverse,Release.branch,mul_div_cancel_right₀ _ (factor_pos b z hy).ne',
    Release.transverseK,Fan.body,zero_mul,zero_add,add_zero]

theorem plateau_law (a : Fluid) (u : ℝ) (hy : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    waterLaw d b z a (wet d a u b i) (drift d (z 0)) := by
  rw [waterLaw,wet_K d b i z a u hy]
  obtain ⟨hp,he⟩ := wet_eos d a u b i z hy
  refine ⟨rfl,wet_temp_pos d a u b i z hy,effCv_pos a b z hy,hp,he,
    wet_cv_conserved d a u b i z hy,Release.plateaux d a u b i z,
    (conductivity_pos d a b z hy).le,?_⟩
  intro j
  fin_cases j
  · change (0:ℝ) = _ * 0
    rw [mul_zero]
  · simpa [jointNormal] using wet_fourier d a u b i z hy 1
  change (0:ℝ) = _ * 0
  rw [mul_zero]

theorem case_law {B : Body} (hy : z 2 ∈ Set.Icc (0 : ℝ) 1)
    (h : wetCase d b i z S B) :
    B.v z 2 = lateral d b i z ∧ waterLaw d b z S.liquid B (drift d (z 0)) := by
  rcases h with ⟨a,u,ha,rfl⟩|⟨rfl,ht,hc⟩
  · refine ⟨rfl,?_⟩
    have k := plateau_law d b i z a u hy
    simp only [waterLaw,effCv,ha] at k ⊢
    exact k
  refine ⟨rfl,?_⟩
  rw [waterLaw,fan_K d b i z _ _ _ _ hy]
  obtain ⟨hp,he⟩ := Release.eos d _ _ _ _ b i hc hy
  exact ⟨rfl,Release.temp_pos d _ _ _ _ b i hc hy,effCv_pos S.liquid b z hy,hp,he,
    Release.cv_conserved d _ _ _ _ b i ht hc hy,Release.dilating d _ _ _ _ b i ht hc,
    Release.transverse_nonneg d _ _ _ _ b hc hy,Release.fourier d _ _ _ _ b i ht hc hy⟩

theorem liquid (hz : z ∈ w.box) (hl : S.material z = .liquid) :
    relative d w b z = drift d (z 0) ∧ 0 < relative d w b z ∧
    waterLaw d b z S.liquid (field d w b i z) (relative d w b z) := by
  have k (j : Bool) : wetCase d b j z S (field d w b j z) := by
    have p := classification d w b j z hz
    rw [kind,hl] at p
    exact p
  have e (j : Bool) := case_law d b j z hz.2.2.1 (k j)
  have hr : relative d w b z = drift d (z 0) := by
    rw [relative,(e true).1,(e false).1]
    simp only [lateral,sign,if_true,Bool.false_eq_true,if_false]
    ring
  rw [hr]
  exact ⟨rfl,drift_pos d _,(e i).2⟩

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.wet_K
#print axioms Kasumi.Impact.Solution.fan_K
#print axioms Kasumi.Impact.Solution.plateau_law
#print axioms Kasumi.Impact.Solution.case_law
#print axioms Kasumi.Impact.Solution.liquid
