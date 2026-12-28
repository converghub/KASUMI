import DeepFloorInlet
import LargeLowerArc

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private theorem coupon15 :
    totalCost 128 80 (671088640*24) 100000000000 38632441 1000000 (arcGrid 80 24 a) 0 = 2004706154202 := by
  decide +kernel

def anchor15 : Coupon 128 80 671088640 24 a (24891346837146/1000000000000) 20 where
  U := 38632441
  D := 1000000
  S := 100000000000
  B := 2004706154202
  cost := coupon15
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon16 :
    totalCost 128 80 (671088640*25) 100000000000 39374007 1000000 (arcGrid 80 25 a) 0 = 2004618829454 := by
  decide +kernel

def anchor16 : Coupon 128 80 671088640 25 a (25439596831667/1000000000000) 20 where
  U := 39374007
  D := 1000000
  S := 100000000000
  B := 2004618829454
  cost := coupon16
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon17 :
    totalCost 128 80 (671088640*26) 100000000000 40138725 1000000 (arcGrid 80 26 a) 0 = 2004541963334 := by
  decide +kernel

def anchor17 : Coupon 128 80 671088640 26 a (25952623385021/1000000000000) 20 where
  U := 40138725
  D := 1000000
  S := 100000000000
  B := 2004541963334
  cost := coupon17
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon18 :
    totalCost 128 80 (671088640*27) 100000000000 40928335 1000000 (arcGrid 80 27 a) 0 = 2004474249928 := by
  decide +kernel

def anchor18 : Coupon 128 80 671088640 27 a (26430405665851/1000000000000) 20 where
  U := 40928335
  D := 1000000
  S := 100000000000
  B := 2004474249928
  cost := coupon18
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

private theorem coupon19 :
    totalCost 128 80 (671088640*29) 100000000000 42589583 1000000 (arcGrid 80 29 a) 0 = 2004362655532 := by
  decide +kernel

def anchor19 : Coupon 128 80 671088640 29 a (27280143060368/1000000000000) 20 where
  U := 42589583
  D := 1000000
  S := 100000000000
  B := 2004362655532
  cost := coupon19
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.anchor15
