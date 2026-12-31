import ImpactFluxExport

-- Read the exact rational data and replay with the KASUMI formal library.
namespace Kasumi.Impact.CubicFlux.Record.Rf8dd0a603d5cb4e1ccf7de63
open Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def source : Source := ⟨2, 1, 1, (1 / 4)⟩
def report : Free := ⟨(1 / 4), (3 / 4), (1 / 2), (1 / 4), .compatible ((3 / 8)) ⟨(1 / 2), (1 / 2), (1 / 2), (1 / 2), (141421356237309504880168872420969807 / 100000000000000000000000000000000000), (8838834764831844055010554526310613 / 6250000000000000000000000000000000), 0, 0⟩⟩

theorem verified : report.Sound source :=
  report.certify source (by decide +kernel)

end Kasumi.Impact.CubicFlux.Record.Rf8dd0a603d5cb4e1ccf7de63
#print axioms Kasumi.Impact.CubicFlux.Record.Rf8dd0a603d5cb4e1ccf7de63.verified
