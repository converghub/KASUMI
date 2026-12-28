import DeepFloorOceanFace0
import DeepFloorOceanFace1
import DeepFloorOceanFace2
import DeepFloorOceanFace3
import DeepFloorOceanFace4
import DeepFloorOceanFace5

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def prices (i : ℕ) : ℝ :=
    if i = 0 then 93277677/200000000000000 else
    if i = 1 then 365592839/1000000000000000 else
    if i = 2 then 20758591/200000000000000 else
    if i = 3 then 9164191/125000000000000 else
    if i = 4 then 119506123/500000000000000 else
    if i = 5 then 521852777/1000000000000000 else
    0

theorem table : Gale.Table kernel (5163/5120) (4457687/2000000) (2621413/1000000) (1/10) 5 (176995273/9765625000) := by
  refine Gale.table (u:=prices) ?_ (by norm_num [Finset.sum_range_succ,prices])
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5

theorem routing : Transit 128 80 5 (5163/5120) ((3521260275982/1000000000000)+(1/10)) (4027400943732/1000000000000)
    ((1133953/500000)+(1/10)) (2683913/1000000) ((2571/10000)-(1/10))
    (5/128) (1/16) (5) (351496985933/250000000000) (663997/125000) where
  bank := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,(144123/500000),?_,?_⟩ <;> norm_num
  signQ := by norm_num
  positive := by norm_num
  first := by norm_num
  length := by decide
  start := by decide
  endpt := by decide
  short := by norm_num
  turnH := by norm_num
  turnV := by norm_num
  upperH := by norm_num
  upperV := by norm_num
  sign := by norm_num
  bound := by norm_num

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.table
#print axioms Kasumi.Grid.Deep.Tide.Ocean.routing
