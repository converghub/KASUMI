import DeepFloorInlet
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon20 :
    totalCost 128 80 (671088640*32) 100000000000 45316761 1000000 (arcGrid 80 32 a) 0 = 2004242818876 := by
  decide +kernel

def anchor20 : Coupon 128 80 671088640 32 a (28289817574166/1000000000000) 20 where
  U := 45316761
  D := 1000000
  S := 100000000000
  B := 2004242818876
  cost := coupon20
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon21 :
    totalCost 128 80 (671088640*35) 100000000000 48382118 1000000 (arcGrid 80 35 a) 0 = 2004168081432 := by
  decide +kernel

def anchor21 : Coupon 128 80 671088640 35 a (28981048111427/1000000000000) 20 where
  U := 48382118
  D := 1000000
  S := 100000000000
  B := 2004168081432
  cost := coupon21
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon22 :
    totalCost 128 80 (671088640*37) 100000000000 50650648 1000000 (arcGrid 80 37 a) 0 = 2004138880440 := by
  decide +kernel

def anchor22 : Coupon 128 80 671088640 37 a (29264726473435/1000000000000) 20 where
  U := 50650648
  D := 1000000
  S := 100000000000
  B := 2004138880440
  cost := coupon22
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon23 :
    totalCost 128 80 (671088640*38) 100000000000 51862346 1000000 (arcGrid 80 38 a) 0 = 2004130033058 := by
  decide +kernel

def anchor23 : Coupon 128 80 671088640 38 a (29353387606229/1000000000000) 20 where
  U := 51862346
  D := 1000000
  S := 100000000000
  B := 2004130033058
  cost := coupon23
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon24 :
    totalCost 128 80 (671088640*39) 100000000000 53130781 1000000 (arcGrid 80 39 a) 0 = 2004124719086 := by
  decide +kernel

def anchor24 : Coupon 128 80 671088640 39 a (29406586955216/1000000000000) 20 where
  U := 53130781
  D := 1000000
  S := 100000000000
  B := 2004124719086
  cost := coupon24
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.anchor20
