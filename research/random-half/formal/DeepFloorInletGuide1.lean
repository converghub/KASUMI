import DeepFloorInlet
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon5 :
    totalCost 128 80 (671088640*9) 100000000000 29123665 1000000 (arcGrid 80 9 a) 0 = 2010600307430 := by
  decide +kernel

def anchor5 : Coupon 128 80 671088640 9 a (12400089852412/1000000000000) 20 where
  U := 29123665
  D := 1000000
  S := 100000000000
  B := 2010600307430
  cost := coupon5
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon6 :
    totalCost 128 80 (671088640*10) 100000000000 29734771 1000000 (arcGrid 80 10 a) 0 = 2009439770706 := by
  decide +kernel

def anchor6 : Coupon 128 80 671088640 10 a (13490809200878/1000000000000) 20 where
  U := 29734771
  D := 1000000
  S := 100000000000
  B := 2009439770706
  cost := coupon6
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon7 :
    totalCost 128 80 (671088640*12) 100000000000 30934683 1000000 (arcGrid 80 12 a) 0 = 2007830154700 := by
  decide +kernel

def anchor7 : Coupon 128 80 671088640 12 a (15554773888046/1000000000000) 20 where
  U := 30934683
  D := 1000000
  S := 100000000000
  B := 2007830154700
  cost := coupon7
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon8 :
    totalCost 128 80 (671088640*14) 100000000000 32128131 1000000 (arcGrid 80 14 a) 0 = 2006789737782 := by
  decide +kernel

def anchor8 : Coupon 128 80 671088640 14 a (17468591468473/1000000000000) 20 where
  U := 32128131
  D := 1000000
  S := 100000000000
  B := 2006789737782
  cost := coupon8
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon9 :
    totalCost 128 80 (671088640*16) 100000000000 33336630 1000000 (arcGrid 80 16 a) 0 = 2006078240884 := by
  decide +kernel

def anchor9 : Coupon 128 80 671088640 16 a (19236959835287/1000000000000) 20 where
  U := 33336630
  D := 1000000
  S := 100000000000
  B := 2006078240884
  cost := coupon9
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.anchor5
