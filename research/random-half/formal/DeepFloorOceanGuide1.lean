import DeepFloorOcean
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon5 :
    totalCost 128 80 (671088640*9) 100000000000 16919348 1000000 (arcGrid 80 9 a) 0 = 2228710297900 := by
  decide +kernel

def anchor5 : Coupon 128 80 671088640 9 a (22505927032326/1000000000000) 20 where
  U := 16919348
  D := 1000000
  S := 100000000000
  B := 2228710297900
  cost := coupon5
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon6 :
    totalCost 128 80 (671088640*10) 100000000000 17382244 1000000 (arcGrid 80 10 a) 0 = 2202727213022 := by
  decide +kernel

def anchor6 : Coupon 128 80 671088640 10 a (24191020130469/1000000000000) 20 where
  U := 17382244
  D := 1000000
  S := 100000000000
  B := 2202727213022
  cost := coupon6
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon7 :
    totalCost 128 80 (671088640*12) 100000000000 18303079 1000000 (arcGrid 80 12 a) 0 = 2162841551594 := by
  decide +kernel

def anchor7 : Coupon 128 80 671088640 12 a (27306989549587/1000000000000) 20 where
  U := 18303079
  D := 1000000
  S := 100000000000
  B := 2162841551594
  cost := coupon7
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon8 :
    totalCost 128 80 (671088640*14) 100000000000 19229556 1000000 (arcGrid 80 14 a) 0 = 2135052247494 := by
  decide +kernel

def anchor8 : Coupon 128 80 671088640 14 a (30120712156346/1000000000000) 20 where
  U := 19229556
  D := 1000000
  S := 100000000000
  B := 2135052247494
  cost := coupon8
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon9 :
    totalCost 128 80 (671088640*16) 100000000000 20167400 1000000 (arcGrid 80 16 a) 0 = 2115242666294 := by
  decide +kernel

def anchor9 : Coupon 128 80 671088640 16 a (32665549560740/1000000000000) 20 where
  U := 20167400
  D := 1000000
  S := 100000000000
  B := 2115242666294
  cost := coupon9
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.anchor5
