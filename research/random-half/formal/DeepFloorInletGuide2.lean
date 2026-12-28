import DeepFloorInlet
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon10 :
    totalCost 128 80 (671088640*18) 100000000000 34577270 1000000 (arcGrid 80 18 a) 0 = 2005571342398 := by
  decide +kernel

def anchor10 : Coupon 128 80 671088640 18 a (20862433784897/1000000000000) 20 where
  U := 34577270
  D := 1000000
  S := 100000000000
  B := 2005571342398
  cost := coupon10
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon11 :
    totalCost 128 80 (671088640*20) 100000000000 35864652 1000000 (arcGrid 80 20 a) 0 = 2005199092194 := by
  decide +kernel

def anchor11 : Coupon 128 80 671088640 20 a (22346327512073/1000000000000) 20 where
  U := 35864652
  D := 1000000
  S := 100000000000
  B := 2005199092194
  cost := coupon11
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon12 :
    totalCost 128 80 (671088640*21) 100000000000 36530058 1000000 (arcGrid 80 21 a) 0 = 2005049622038 := by
  decide +kernel

def anchor12 : Coupon 128 80 671088640 21 a (23035386435207/1000000000000) 20 where
  U := 36530058
  D := 1000000
  S := 100000000000
  B := 2005049622038
  cost := coupon12
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon13 :
    totalCost 128 80 (671088640*22) 100000000000 37212091 1000000 (arcGrid 80 22 a) 0 = 2004919519974 := by
  decide +kernel

def anchor13 : Coupon 128 80 671088640 22 a (23689236334838/1000000000000) 20 where
  U := 37212091
  D := 1000000
  S := 100000000000
  B := 2004919519974
  cost := coupon13
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon14 :
    totalCost 128 80 (671088640*23) 100000000000 37912349 1000000 (arcGrid 80 23 a) 0 = 2004805833368 := by
  decide +kernel

def anchor14 : Coupon 128 80 671088640 23 a (24307889985483/1000000000000) 20 where
  U := 37912349
  D := 1000000
  S := 100000000000
  B := 2004805833368
  cost := coupon14
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.anchor10
