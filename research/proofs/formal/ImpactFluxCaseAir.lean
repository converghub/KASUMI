import ImpactFluxExport

-- Read the exact rational data and replay with the KASUMI formal library.
namespace Kasumi.Impact.CubicFlux.Record.R3f8a803ffc0b8a37c8cde11c
open Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def source : Source := ⟨(7 / 5), 1, 1, (1 / 5)⟩
def report : Fixed := ⟨2, (3 / 4), (8 / 3), (8 / 5), (16 / 35), (189322340376600835424195576429301259 / 100000000000000000000000000000000000), (189322340628209483123631717900441303 / 100000000000000000000000000000000000), (189322340376600835424195576429301259 / 500000000000000000000000000000000000), (75728936251283793249452687160176521 / 200000000000000000000000000000000000), 32, false, .unchecked⟩

theorem verified : report.Sound source :=
  report.certify source (by decide +kernel)

end Kasumi.Impact.CubicFlux.Record.R3f8a803ffc0b8a37c8cde11c
#print axioms Kasumi.Impact.CubicFlux.Record.R3f8a803ffc0b8a37c8cde11c.verified
