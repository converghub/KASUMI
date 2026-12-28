import DeepFloorOcean
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon15 :
    totalCost 128 80 (671088640*24) 100000000000 24161761 1000000 (arcGrid 80 24 a) 0 = 2075165497104 := by
  decide +kernel

def anchor15 : Coupon 128 80 671088640 24 a (40499558685418/1000000000000) 20 where
  U := 24161761
  D := 1000000
  S := 100000000000
  B := 2075165497104
  cost := coupon15
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon16 :
    totalCost 128 80 (671088640*25) 100000000000 24702241 1000000 (arcGrid 80 25 a) 0 = 2072516364790 := by
  decide +kernel

def anchor16 : Coupon 128 80 671088640 25 a (41237158966122/1000000000000) 20 where
  U := 24702241
  D := 1000000
  S := 100000000000
  B := 2072516364790
  cost := coupon16
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon17 :
    totalCost 128 80 (671088640*26) 100000000000 25254838 1000000 (arcGrid 80 26 a) 0 = 2070176095522 := by
  decide +kernel

def anchor17 : Coupon 128 80 671088640 26 a (41924132295172/1000000000000) 20 where
  U := 25254838
  D := 1000000
  S := 100000000000
  B := 2070176095522
  cost := coupon17
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon18 :
    totalCost 128 80 (671088640*27) 100000000000 25820518 1000000 (arcGrid 80 27 a) 0 = 2068108010832 := by
  decide +kernel

def anchor18 : Coupon 128 80 671088640 27 a (42561145017915/1000000000000) 20 where
  U := 25820518
  D := 1000000
  S := 100000000000
  B := 2068108010832
  cost := coupon18
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon19 :
    totalCost 128 80 (671088640*29) 100000000000 26995250 1000000 (arcGrid 80 29 a) 0 = 2064676020222 := by
  decide +kernel

def anchor19 : Coupon 128 80 671088640 29 a (43687622869418/1000000000000) 20 where
  U := 26995250
  D := 1000000
  S := 100000000000
  B := 2064676020222
  cost := coupon19
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.anchor15
