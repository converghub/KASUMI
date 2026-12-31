import ImpactDilate
import ImpactReleaseEdge
import ImpactSecondCell

/-! Pull back the entropy current, including heat divided by temperature,
to the closed similarity chart. The fluxes need no common pointwise
limit at the collapsed starting section. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge MeasureTheory

variable (d : Setup) (a : Fluid) (u x t : ℝ) (b i : Bool) {z : X} {q e : ℝ}

def chartTemp (s : Scalar) (z : X) :=
  Fan.P a u (s z) / ((a.g.γ - 1) * Fan.rho a u (s z)) / a.g.cv * factor b z

def chartFlux (s : Scalar) : Current :=
  crossCurrent (model d a u b i s) (wetEntropy a b)
    (fun z => (model d a u b i s).q z 1 / chartTemp a u b s z)

theorem chart_smooth {s : Scalar} (hs : ContDiffAt ℝ 1 s z)
    (hc : 0 < Fan.C a u (s z)) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) (k : Slot) :
    ContDiffAt ℝ 1 (chartFlux d a u b i s k) z := by
  obtain ⟨_,hr,hP,_,_⟩ := Fan.profile_smooth a u hc
  have hrho := hr.comp z hs
  have hden := mul_pos (sub_pos.mpr a.g.exponent) (Fan.rho_pos a u hc)
  have ht : ContDiffAt ℝ 1 (chartTemp a u b s) z :=
    (((hP.comp z hs).div (contDiffAt_const.mul hrho) hden.ne').div_const _).mul
      (factor_smooth b).contDiffAt
  have hp : 0 < chartTemp a u b s z :=
    mul_pos (div_pos (div_pos (Fan.P_pos a u hc) hden) a.g.capacity) (factor_pos b z hz)
  have hq : ContDiffAt ℝ 1 (fun r => (model d a u b i s).q r 1) z :=
    hrho.mul (((drift_smooth d).contDiffAt.pow 2).mul (y_smooth b).contDiffAt)
  have he : ContDiffAt ℝ 1 (wetEntropy a b) z :=
    (contDiffAt_const.div (factor_smooth b).contDiffAt (factor_pos b z hz).ne').mul contDiffAt_const
  refine ((model_smooth d a u b i hs hc .density k).mul he).add ?_
  by_cases hk : k = 2
  · simp only [hk,if_true]
    exact hq.div ht hp.ne'
  simp only [if_neg hk]
  exact contDiffAt_const

theorem chart_agrees (s : Scalar) {r : X} (ht : z 0 = r 0) (hy : z 2 = r 2)
    (h : s z = Fan.xi x t r) (k : Slot) :
    chartFlux d a u b i s k z = entropyFlux d a u x t b i k r := by
  rw [entropy_current,chartFlux,crossCurrent,crossCurrent]
  have hm : mass (model d a u b i s) k z = mass (branch d a u x t b i) k r :=
    model_agrees d a u x t b i s ht hy h .density k
  rw [hm]
  simp only [model,branch,Fan.body,chartTemp,wetEntropy,effCv,factor,y,h,ht,hy]

theorem regular_flux (hq : -a.P < q) (hn : q < 0) :
    Apex.Regular t e (left a u x t) (right a u x t q) (entropyFlux d a u x t b i)
      (chartFlux d a u b i (Fan.raySpeed a u q)) := by
  refine ⟨?_,?_,?_,Or.inl ?_⟩
  · intro k z hz
    obtain ⟨_,hx,hy,_⟩ := (reference_iff z).mp hz
    exact chart_smooth d a u b i (s := Fan.raySpeed a u q)
      (contDiffAt_const.add (contDiffAt_const.mul (contDiff_apply ℝ ℝ (1 : Slot)).contDiffAt))
      (Fan.ray_bound a u hq hn z hx.2) hy k
  · intro k z ht
    exact chart_agrees d a u x t b i (Fan.raySpeed a u q) (z := z)
      (r := chart (left a u x t) (right a u x t q) z) rfl rfl
      (Fan.ray_rate a u x t q ht).symm k
  · intro k z hz ht
    let p := chart (left a u x t) (right a u x t q) z
    obtain ⟨_,hx,hy,_⟩ := (reference_iff z).mp hz
    have h : 0 < Fan.C a u (Fan.xi x t p) := by
      rw [show Fan.xi x t p = _ from Fan.ray_rate a u x t q ht]
      exact Fan.ray_bound a u hq hn z hx.2
    have he : entropyFlux d a u x t b i k = chartFlux d a u b i (Fan.xi x t) k :=
      funext fun r => (chart_agrees d a u x t b i _ (z := r) rfl rfl rfl k).symm
    rw [he]
    exact (chart_smooth d a u b i (Fan.xi_smooth x t (z := p) ht) h hy k).differentiableAt le_rfl
  simp [width,left,right,path_start]

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.chart_smooth
#print axioms Kasumi.Impact.Film.Release.Second.chart_agrees
#print axioms Kasumi.Impact.Film.Release.Second.regular_flux
