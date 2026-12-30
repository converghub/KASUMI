import ImpactFluxExport

-- Read the exact rational data and replay with the KASUMI formal library.
namespace Kasumi.Impact.CubicFlux.Record.R80152d43a22f10d78da93ad9
open Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def source : Source := ⟨(7 / 5), 1, 1, (1 / 5)⟩
def report : Free := ⟨(1 / 5), (3 / 5), (2 / 5), (1 / 5), .compatible ((3 / 10)) ⟨(10057978946700626309 / 18446744073709551616), (10057978946701370471 / 18446744073709551616), (545244131241314232687745350292018997 / 1000000000000000000000000000000000000), (545244131241354573790599408189549991 / 1000000000000000000000000000000000000), (74144825618867124392779942262231841 / 50000000000000000000000000000000000), (148289651237740826125715057564057739 / 100000000000000000000000000000000000), 32, 32⟩⟩

theorem verified : report.Sound source :=
  report.certify source (by decide +kernel)

end Kasumi.Impact.CubicFlux.Record.R80152d43a22f10d78da93ad9
#print axioms Kasumi.Impact.CubicFlux.Record.R80152d43a22f10d78da93ad9.verified
