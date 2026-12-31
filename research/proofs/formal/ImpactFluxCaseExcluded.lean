import ImpactFluxExport

-- Read the exact rational data and replay with the KASUMI formal library.
namespace Kasumi.Impact.CubicFlux.Record.Rcae7bc0bd64fe6df732f32a5
open Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def source : Source := ⟨2, 1, 1, (1 / 4)⟩
def report : Fixed := ⟨4, (15 / 16), (8 / 3), (8 / 5), (2 / 25), (133333333333333333333333333333333333 / 50000000000000000000000000000000000), (266666666666666666666666666666666667 / 100000000000000000000000000000000000), (333333333333333333333333333333333333 / 500000000000000000000000000000000000), (666666666666666666666666666666666667 / 1000000000000000000000000000000000000), 32, true, .excluded ((333333333333333333333333333333333333 / 500000000000000000000000000000000000))⟩

theorem verified : report.Sound source :=
  report.certify source (by decide +kernel)

end Kasumi.Impact.CubicFlux.Record.Rcae7bc0bd64fe6df732f32a5
#print axioms Kasumi.Impact.CubicFlux.Record.Rcae7bc0bd64fe6df732f32a5.verified
