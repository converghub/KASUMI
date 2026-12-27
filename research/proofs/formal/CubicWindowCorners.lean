import CubicWindowContact

/-! For a requested budget, the maximum of the required boundary polynomial is at zero, the right endpoint or a uniquely located turning point. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

theorem corner_zero (hD : 3/4≤D) (hh : 0≤h) (hh' : h≤1/2) :
    Envelope D h A ↔ 0≤A := by
  constructor
  · intro he
    simpa [curve] using he 0 ⟨le_rfl,hh⟩
  intro ha s hs
  refine le_trans ?_ ha
  have hu := hs.2.trans hh'
  have hv := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hD) hs.1
  have ht := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (show s-3/2≤0 by linarith only [hu])
  unfold curve
  linarith only [hv,ht]

theorem corner_right (hD : D≤shoulder h) (hh : 0≤h) (hh' : h≤1/2) :
    Envelope D h A ↔ curve D h≤A := by
  refine ⟨fun he => he _ ⟨hh,le_rfl⟩,?_⟩
  intro ha s hs
  refine le_trans ?_ ha
  have hu := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hD)
  have hv := mul_nonneg (sq_nonneg (h-s)) (show 0≤3/2-2*h-s by linarith only [hh',hs.2])
  unfold shoulder at hu
  unfold curve
  linarith only [hu,hv]

theorem corner_interior (hu : u∈Icc (0:ℝ) h) (hh : h≤1/2) (he : D=shoulder u) :
    Envelope D h A ↔ curve D u≤A := by
  refine ⟨fun hf => hf _ hu,?_⟩
  intro ha s hs
  refine le_trans ?_ ha
  apply sub_nonneg.mp
  rw [he,shoulder,flat_top]
  exact mul_nonneg (sq_nonneg _) (by linarith only [hu.2,hs.2,hh])

theorem inside_root (hD : D<3/4) (hD' : shoulder h<D) :
    let v := √(D/3)
    0≤v ∧ v^2=D/3 ∧ 1/2-v∈Icc (0:ℝ) h ∧ D=shoulder (1/2-v) := by
  have h₀ : 0≤D := le_trans (by unfold shoulder;positivity) hD'.le
  have hu := Real.sq_sqrt (div_nonneg h₀ (by norm_num : (0:ℝ)≤3))
  have hv := Real.sqrt_nonneg (D/3)
  unfold shoulder at hD'
  refine ⟨hv,hu,⟨?_,?_⟩,?_⟩
  · nlinarith only [hu,hD,hv]
  · nlinarith only [hu,hD',hv]
  rw [shoulder,sub_sub_cancel,hu]
  ring

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.corner_zero
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.corner_right
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.corner_interior
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.inside_root
