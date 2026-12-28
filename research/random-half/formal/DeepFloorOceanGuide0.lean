import DeepFloorOcean
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon0 :
    totalCost 128 80 (671088640*4) 100000000000 14617398 1000000 (arcGrid 80 4 a) 0 = 2458209274594 := by
  decide +kernel

def anchor0 : Coupon 128 80 671088640 4 a (12206495149243/1000000000000) 20 where
  U := 14617398
  D := 1000000
  S := 100000000000
  B := 2458209274594
  cost := coupon0
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon1 :
    totalCost 128 80 (671088640*5) 100000000000 15080077 1000000 (arcGrid 80 5 a) 0 = 2402603361354 := by
  decide +kernel

def anchor1 : Coupon 128 80 671088640 5 a (14605423996588/1000000000000) 20 where
  U := 15080077
  D := 1000000
  S := 100000000000
  B := 2402603361354
  cost := coupon1
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon2 :
    totalCost 128 80 (671088640*6) 100000000000 15534805 1000000 (arcGrid 80 6 a) 0 = 2348209413144 := by
  decide +kernel

def anchor2 : Coupon 128 80 671088640 6 a (16803184744645/1000000000000) 20 where
  U := 15534805
  D := 1000000
  S := 100000000000
  B := 2348209413144
  cost := coupon2
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon3 :
    totalCost 128 80 (671088640*7) 100000000000 15989868 1000000 (arcGrid 80 7 a) 0 = 2299631165928 := by
  decide +kernel

def anchor3 : Coupon 128 80 671088640 7 a (18832927009272/1000000000000) 20 where
  U := 15989868
  D := 1000000
  S := 100000000000
  B := 2299631165928
  cost := coupon3
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon4 :
    totalCost 128 80 (671088640*8) 100000000000 16453469 1000000 (arcGrid 80 8 a) 0 = 2260266718724 := by
  decide +kernel

def anchor4 : Coupon 128 80 671088640 8 a (20725303572017/1000000000000) 20 where
  U := 16453469
  D := 1000000
  S := 100000000000
  B := 2260266718724
  cost := coupon4
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.anchor0
