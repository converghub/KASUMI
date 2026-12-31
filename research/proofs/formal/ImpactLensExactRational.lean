import ImpactLensExactBudget

/-! Exact rational generation of the response, inverse and error budget. The two non-distorted readings recover shock heat and the signed total. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def embed (m : Modes ℚ) : Modes ℝ :=
  ⟨m.a,m.b,m.c,m.d,m.e,m.f,m.g,m.h⟩

theorem cast_coeff (h a b : ℚ) :
    coeff (K:=ℝ) h a b = embed (coeff h a b) := by
  simp [coeff,embed]

variable (m : Modes ℚ)

theorem cast_determinant : ((determinant m : ℚ) : ℝ) = determinant (embed m) := by
  simp [determinant,embed]

theorem cast_shock (p : ℚ) (j : Fin 5) :
    ((shockRow p j : ℚ) : ℝ) = shockRow (K:=ℝ) p j := by
  fin_cases j <;> simp [shockRow]

theorem cast_row (a b c : ℚ) (j : Fin 5) :
    ((row a b c j : ℚ) : ℝ) = row (K:=ℝ) a b c j := by
  fin_cases j <;> simp [row]

theorem cast_rows (p : ℚ) (i j : Fin 5) :
    ((decodeRows m p i j : ℚ) : ℝ) = decodeRows (embed m) p i j := by
  fin_cases i <;> simp [decodeRows,cast_shock,cast_determinant,dragRow,fluidRow,
    solidRow,cast_row,embed]

theorem cast_cost (p : ℚ) (i : Fin 5) :
    ((massCost m p i : ℚ) : ℝ) = massCost (embed m) p i := by
  simp only [massCost,Rat.cast_sum,Rat.cast_abs,cast_rows]

theorem cast_peak : ((peak m : ℚ) : ℝ) = peak (embed m) := by
  simp only [peak,Rat.cast_max,cast_cost,Rat.cast_zero]

theorem cast_signal (p : ℚ) (x : Fin 5 → ℚ) (i : Fin 5) :
    ((simulate m p x i : ℚ) : ℝ) = simulate (embed m) p (fun j => x j) i := by
  fin_cases i <;> simp [simulate,embed]

theorem cast_solution (p : ℚ) (x : Fin 5 → ℚ) (i : Fin 5) :
    ((solution m p x i : ℚ) : ℝ) = solution (embed m) p (fun j => x j) i := by
  simp only [solution,Rat.cast_sum,Rat.cast_div,Rat.cast_mul,cast_rows]

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cast_coeff
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cast_determinant
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cast_shock
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cast_row
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cast_rows
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cast_cost
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cast_peak
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cast_signal
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cast_solution
