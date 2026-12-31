import ImpactCylinderRimIntegrals

/-! Four checked moment vectors, with the station value treated separately.
Widths at the seam change only for the second reading. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def lowMean : Channels := ![0,1,0,1/2,18/35]
def highMean : Channels := ![0,1,1/2,18/35,1/2]
def lowSquare : Channels := ![0,1/3,0,1/15,46/315]
def highSquare : Channels := ![0,7/3,22/15,74/63,22/15]
def seamValue : Channels := ![0,1,0,0,0]

theorem lowMean_eq (j : Fin 5) : pieceSum (bottomCoeffs j) 0 1 0 = lowMean j := by
  fin_cases j <;> norm_num [pieceSum,Fin.sum_univ_succ,bottomCoeffs,lowMean]

theorem highMean_eq (j : Fin 5) : pieceSum (topCoeffs j) 1 2 0 = highMean j := by
  fin_cases j <;> norm_num [pieceSum,Fin.sum_univ_succ,topCoeffs,highMean]

theorem lowSquare_eq (j : Fin 5) : pieceSum (bottomCoeffs j) 0 1 2 = lowSquare j := by
  fin_cases j <;> norm_num [pieceSum,Fin.sum_univ_succ,bottomCoeffs,lowSquare]

theorem highSquare_eq (j : Fin 5) : pieceSum (topCoeffs j) 1 2 2 = highSquare j := by
  fin_cases j <;> norm_num [pieceSum,Fin.sum_univ_succ,topCoeffs,highSquare]

theorem seamValue_eq (j : Fin 5) : masks j 1 = seamValue j := by
  rw [congrFun (masks_lower 1 le_rfl) j,rise_after le_rfl]
  fin_cases j <;> simp [seamValue,bulge]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.lowMean_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.highMean_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.lowSquare_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.highSquare_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.seamValue_eq
