import DeepFloorInlet
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon0 :
    totalCost 128 80 (671088640*4) 100000000000 25719121 1000000 (arcGrid 80 4 a) 0 = 2029053413026 := by
  decide +kernel

def anchor0 : Coupon 128 80 671088640 4 a (6269412547223/1000000000000) 20 where
  U := 25719121
  D := 1000000
  S := 100000000000
  B := 2029053413026
  cost := coupon0
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon1 :
    totalCost 128 80 (671088640*5) 100000000000 26475202 1000000 (arcGrid 80 5 a) 0 = 2021789392060 := by
  decide +kernel

def anchor1 : Coupon 128 80 671088640 5 a (7599230414305/1000000000000) 20 where
  U := 26475202
  D := 1000000
  S := 100000000000
  B := 2021789392060
  cost := coupon1
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon2 :
    totalCost 128 80 (671088640*6) 100000000000 27183377 1000000 (arcGrid 80 6 a) 0 = 2017251812236 := by
  decide +kernel

def anchor2 : Coupon 128 80 671088640 6 a (8871482928673/1000000000000) 20 where
  U := 27183377
  D := 1000000
  S := 100000000000
  B := 2017251812236
  cost := coupon2
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon3 :
    totalCost 128 80 (671088640*7) 100000000000 27854783 1000000 (arcGrid 80 7 a) 0 = 2014243785410 := by
  decide +kernel

def anchor3 : Coupon 128 80 671088640 7 a (10093020763504/1000000000000) 20 where
  U := 27854783
  D := 1000000
  S := 100000000000
  B := 2014243785410
  cost := coupon3
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon4 :
    totalCost 128 80 (671088640*8) 100000000000 28499006 1000000 (arcGrid 80 8 a) 0 = 2012138353832 := by
  decide +kernel

def anchor4 : Coupon 128 80 671088640 8 a (11268217582995/1000000000000) 20 where
  U := 28499006
  D := 1000000
  S := 100000000000
  B := 2012138353832
  cost := coupon4
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.anchor0
