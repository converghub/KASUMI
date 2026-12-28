import DeepFloorInlet
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon25 :
    totalCost 128 80 (671088640*40) 100000000000 54460242 1000000 (arcGrid 80 40 a) 0 = 2004122911374 := by
  decide +kernel

def anchor25 : Coupon 128 80 671088640 40 a (29424320519284/1000000000000) 20 where
  U := 54460242
  D := 1000000
  S := 100000000000
  B := 2004122911374
  cost := coupon25
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.anchor25
