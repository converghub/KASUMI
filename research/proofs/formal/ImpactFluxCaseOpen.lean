import ImpactFluxExport

-- Read the exact rational data and replay with the KASUMI formal library.
namespace Kasumi.Impact.CubicFlux.Record.Rcaf63e00a1223f606adb9cc7
open Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def source : Source := ⟨3, 1, 1, (1 / 3)⟩
def report : Free := ⟨(333333333333333333333333333333333333 / 1000000000000000000000000000000000000), 1, (2 / 3), (1 / 3), .unchecked⟩

theorem verified : report.Sound source :=
  report.certify source (by decide +kernel)

end Kasumi.Impact.CubicFlux.Record.Rcaf63e00a1223f606adb9cc7
#print axioms Kasumi.Impact.CubicFlux.Record.Rcaf63e00a1223f606adb9cc7.verified
