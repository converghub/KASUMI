import ImpactFluxExport

-- Read the exact rational data and replay with the KASUMI formal library.
namespace Kasumi.Impact.CubicFlux.Record.R7795ca2148acbfd260162948
open Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def source : Source := ⟨3, 1, 1, (1 / 3)⟩
def report : Fixed := ⟨2, (3 / 4), (8 / 5), (8 / 3), (16 / 27), (207999999999999995243036690753713227 / 100000000000000000000000000000000000), (520000000000000701652088113827299 / 250000000000000000000000000000000), (69333333333333331747678896917904409 / 100000000000000000000000000000000000), (86666666666666783608681352304549833 / 125000000000000000000000000000000000), 32, false, .undetermined ((52 / 75))⟩

theorem verified : report.Sound source :=
  report.certify source (by decide +kernel)

end Kasumi.Impact.CubicFlux.Record.R7795ca2148acbfd260162948
#print axioms Kasumi.Impact.CubicFlux.Record.R7795ca2148acbfd260162948.verified
