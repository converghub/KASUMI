import DeepFloorOcean
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon10 :
    totalCost 128 80 (671088640*18) 100000000000 21122956 1000000 (arcGrid 80 18 a) 0 = 2100729539768 := by
  decide +kernel

def anchor10 : Coupon 128 80 671088640 18 a (34962513153236/1000000000000) 20 where
  U := 21122956
  D := 1000000
  S := 100000000000
  B := 2100729539768
  cost := coupon10
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon11 :
    totalCost 128 80 (671088640*20) 100000000000 22102783 1000000 (arcGrid 80 20 a) 0 = 2089861531844 := by
  decide +kernel

def anchor11 : Coupon 128 80 671088640 20 a (37026681077486/1000000000000) 20 where
  U := 22102783
  D := 1000000
  S := 100000000000
  B := 2089861531844
  cost := coupon11
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon12 :
    totalCost 128 80 (671088640*21) 100000000000 22603838 1000000 (arcGrid 80 21 a) 0 = 2085444235778 := by
  decide +kernel

def anchor12 : Coupon 128 80 671088640 21 a (37975133744304/1000000000000) 20 where
  U := 22603838
  D := 1000000
  S := 100000000000
  B := 2085444235778
  cost := coupon12
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon13 :
    totalCost 128 80 (671088640*22) 100000000000 23113446 1000000 (arcGrid 80 22 a) 0 = 2081571497170 := by
  decide +kernel

def anchor13 : Coupon 128 80 671088640 22 a (38869424036162/1000000000000) 20 where
  U := 23113446
  D := 1000000
  S := 100000000000
  B := 2081571497170
  cost := coupon13
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon14 :
    totalCost 128 80 (671088640*23) 100000000000 23632463 1000000 (arcGrid 80 23 a) 0 = 2078166486126 := by
  decide +kernel

def anchor14 : Coupon 128 80 671088640 23 a (39710589986221/1000000000000) 20 where
  U := 23632463
  D := 1000000
  S := 100000000000
  B := 2078166486126
  cost := coupon14
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.anchor10
