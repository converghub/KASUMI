import ImpactCylinderRimExtraction

/-! Classification up to permutation and orientation of all optimal
bounded designs. The converse gives an explicit decoder. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {U : Quad} {V : Fin 5 → Vec} {a ε : ℝ}

theorem extract_limits (ha : 0 < a) (h : Simplex U a) (s : Samples)
    (hs : ∀ i, |s i| ≤ ε) :
    Limits (extract U a s) (ε*1) (ε*(1/a)) (ε*(4/(3*a^2))) := by
  have hk := decode_limits ha s hs
  refine ⟨hk.energy,?_,?_⟩
  · have he : sqv (extract U a s).2.1 = sqv (decode a s).2.1 := by
      simp only [extract,sqv_scale,weighted_square h,Fin.sum_univ_four]
      change ((4*a^2)⁻¹)^2 * (4*a^2*((s 1)^2+(s 2)^2+(s 3)^2+(s 4)^2) -
        a^2*(s 1+s 2+s 3+s 4)^2) = _
      field_simp
      linear_combination -(a^2) * decode_orthogonal ha s
    exact he.le.trans hk.momentum
  simp only [extract,Fin.sum_univ_four]
  exact hk.mass

theorem robust_extract (ha : 0 < a) (j : Fin 5) (hj : V j = 0)
    (h : Simplex (V ∘ j.succAbove) a) (ε : ℝ) :
    Robust V (extract (V ∘ j.succAbove) a ∘ reorder j) ε 1 (1/a) (4/(3*a^2)) := by
  intro I β _ _ p W hp hc φ ht s hs
  rw [Function.comp_apply,extract_difference ha h,← reordered_rows _ j hj]
  apply extract_limits ha h
  intro i
  have he (k : Fin 5) : |s k - measurements V (testRows p W φ) k| ≤ ε := by
    rw [← show energyOnly p W φ (V k) = measurements V (testRows p W φ) k from
      frame_quadratic hp hc ht _]
    exact hs k
  exact Fin.cases (he j) (fun k => he (j.succAbove k)) i

theorem classification (ha : 0 < a) (hε : 0 < ε) (hc : Capped V a) :
    (∃ F, Robust V F ε 1 (1/a) (4/(3*a^2))) ↔ Tetrahedral V a := by
  constructor
  · rintro ⟨F,h⟩
    exact ((extremal_geometry ha hε h hc).2.2 le_rfl).2 le_rfl
  rintro ⟨j,hj,h⟩
  exact ⟨_,robust_extract ha j hj h ε⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.extract_limits
#print axioms Kasumi.Impact.Atlas.Cylinder.robust_extract
#print axioms Kasumi.Impact.Atlas.Cylinder.classification
