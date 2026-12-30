import ImpactLensExactCofactors

/-! An algebraic inverse for every nonsingular shape, with both volume and interface channels. Only five scalar readings enter the formula. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


variable {K : Type} [Field K] {m : Modes K} {p : K}

theorem closure (hp : p ≠ 0) (m : Modes K) (y : Fin 5 → K) :
    ∑ i, solution m p y i = y 0 := by
  unfold solution
  rw [←Finset.sum_div,div_eq_iff hp]
  simp [decodeRows,shockRow,Fin.sum_univ_five]
  ring

theorem invert (hp : p ≠ 0) (hm : determinant m ≠ 0) (x : Fin 5 → K) :
    solution m p (simulate m p x) = x := by
  have he (i : Fin 5) (hi : i ≠ 4) : solution m p (simulate m p x) i = x i := by
    fin_cases i
    · simp [solution,decodeRows,shockRow,simulate,Fin.sum_univ_five]
      field_simp
      ring
    · simp [solution,decodeRows,dragRow,row,simulate,Fin.sum_univ_five]
      field_simp
      unfold determinant
      ring
    · simp [solution,decodeRows,fluidRow,row,simulate,Fin.sum_univ_five]
      field_simp
      unfold determinant
      ring
    · simp [solution,decodeRows,solidRow,row,simulate,Fin.sum_univ_five]
      field_simp
      unfold determinant
      ring
    exact absurd rfl hi
  funext i
  by_cases hi : i = 4
  · subst i
    have hs := closure hp m (simulate m p x)
    rw [Fin.sum_univ_five,he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide)] at hs
    exact add_left_cancel hs
  exact he i hi

theorem decode (d : Shape) {p : ℝ} (hp : 0 < p) (hd : determinant (modes d) ≠ 0)
    (c : Rim.Arc) (x : Channels) :
    solution (modes d) p (lensDesign c (layout d hp) x) = x := by
  rw [forward,invert hp.ne' hd]

theorem nonsingular (d : Shape) {p : ℝ} (hp : 0 < p) (hd : determinant (modes d) ≠ 0)
    (c : Rim.Arc) :
    Function.Bijective (lensDesign c (layout d hp)) := by
  have hi := (show Function.LeftInverse (solution (modes d) p)
    (lensDesign c (layout d hp)) from decode d hp hd c).injective
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.closure
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.invert
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.decode
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.nonsingular
