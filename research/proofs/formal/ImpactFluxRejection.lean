import ImpactFluxCaseAir
import ImpactFluxCaseInverse
import ImpactFluxCaseExcluded
import ImpactFluxCaseEndpoint
import ImpactFluxCaseAlgebraic

/-! Negative controls for the same generated files used by the CAE. Mutations must fail the check, including one at a rounded endpoint. -/
namespace Kasumi.Impact.CubicFlux.Certificate
open Set


open Record

theorem forward_mutations :
    let f := R3f8a803ffc0b8a37c8cde11c.report
    let s := R3f8a803ffc0b8a37c8cde11c.source
    ({ f with P := 0 }).check s = false ∧
    ({ f with d := 1 }).check s = false ∧
    ({ f with hL := f.hU }).check s = false ∧
    ({ f with cU := f.cL }).check s = false ∧
    ({ f with exact := true }).check s = false ∧
    f.check { s with B := 1 } = false := by decide +kernel

theorem rounded_mutation :
    let f := Rcae7bc0bd64fe6df732f32a5.report
    ({ f with offer := .compatible f.hL }).check Rcae7bc0bd64fe6df732f32a5.source = false := by decide +kernel

theorem inverse_mutations :
    let f := R80152d43a22f10d78da93ad9.report
    let s := R80152d43a22f10d78da93ad9.source
    match f.obs with
    | .compatible q i =>
      ({ f with obs := .compatible q {i with NL := i.NU} }).check s = false ∧
      ({ f with obs := .compatible q {i with wU := i.wL} }).check s = false ∧
      ({ f with obs := .compatible q {i with r := i.l} }).check s = false ∧
      ({ f with obs := .excluded q }).check s = false ∧
      ({ f with radius := 0 }).check s = false
    | _ => False := by
  dsimp only [R80152d43a22f10d78da93ad9.report]
  decide +kernel

theorem excluded_limit :
    let f := Rdf64ca4485a5b022cf9b8661.report
    let s := Rdf64ca4485a5b022cf9b8661.source
    match Rf8dd0a603d5cb4e1ccf7de63.report.obs with
    | .compatible _ i =>
      ({ f with obs := .compatible (3*s.B) i }).check s = false
    | _ => False := by
  dsimp only [Rf8dd0a603d5cb4e1ccf7de63.report]
  decide +kernel

end Kasumi.Impact.CubicFlux.Certificate
#print axioms Kasumi.Impact.CubicFlux.Certificate.forward_mutations
#print axioms Kasumi.Impact.CubicFlux.Certificate.rounded_mutation
#print axioms Kasumi.Impact.CubicFlux.Certificate.inverse_mutations
#print axioms Kasumi.Impact.CubicFlux.Certificate.excluded_limit
