import ImpactFluxExport

-- Read the exact rational data and replay with the KASUMI formal library.
namespace Kasumi.Impact.CubicFlux.Record.Rdf64ca4485a5b022cf9b8661
open Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def source : Source := ⟨3, 1, 1, (1 / 3)⟩
def report : Free := ⟨(333333333333333333333333333333333333 / 1000000000000000000000000000000000000), 1, (2 / 3), (1 / 3), .excluded (1)⟩

theorem verified : report.Sound source :=
  report.certify source (by decide +kernel)

end Kasumi.Impact.CubicFlux.Record.Rdf64ca4485a5b022cf9b8661
#print axioms Kasumi.Impact.CubicFlux.Record.Rdf64ca4485a5b022cf9b8661.verified
