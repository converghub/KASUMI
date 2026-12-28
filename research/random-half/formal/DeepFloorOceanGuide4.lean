import DeepFloorOcean
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon20 :
    totalCost 128 80 (671088640*32) 100000000000 28882654 1000000 (arcGrid 80 32 a) 0 = 2060964883622 := by
  decide +kernel

def anchor20 : Coupon 128 80 671088640 32 a (45015673825915/1000000000000) 20 where
  U := 28882654
  D := 1000000
  S := 100000000000
  B := 2060964883622
  cost := coupon20
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon21 :
    totalCost 128 80 (671088640*35) 100000000000 30951460 1000000 (arcGrid 80 35 a) 0 = 2058629086372 := by
  decide +kernel

def anchor21 : Coupon 128 80 671088640 35 a (45918509874877/1000000000000) 20 where
  U := 30951460
  D := 1000000
  S := 100000000000
  B := 2058629086372
  cost := coupon21
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon22 :
    totalCost 128 80 (671088640*37) 100000000000 32451915 1000000 (arcGrid 80 37 a) 0 = 2057714665930 := by
  decide +kernel

def anchor22 : Coupon 128 80 671088640 37 a (46287568636151/1000000000000) 20 where
  U := 32451915
  D := 1000000
  S := 100000000000
  B := 2057714665930
  cost := coupon22
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon23 :
    totalCost 128 80 (671088640*38) 100000000000 33243970 1000000 (arcGrid 80 38 a) 0 = 2057434117160 := by
  decide +kernel

def anchor23 : Coupon 128 80 671088640 38 a (46402742274551/1000000000000) 20 where
  U := 33243970
  D := 1000000
  S := 100000000000
  B := 2057434117160
  cost := coupon23
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon24 :
    totalCost 128 80 (671088640*39) 100000000000 34066695 1000000 (arcGrid 80 39 a) 0 = 2057266575914 := by
  decide +kernel

def anchor24 : Coupon 128 80 671088640 39 a (46471810714488/1000000000000) 20 where
  U := 34066695
  D := 1000000
  S := 100000000000
  B := 2057266575914
  cost := coupon24
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.anchor20
