import DeepFloorInletFace0
import DeepFloorInletFace1
import DeepFloorInletFace2
import DeepFloorInletFace3
import DeepFloorInletFace4
import DeepFloorInletFace5

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def prices (i : ℕ) : ℝ :=
    if i = 0 then 4650053/250000000000000 else
    if i = 1 then 6759453/62500000000000 else
    if i = 2 then 278139439/1000000000000000 else
    if i = 3 then 12129457/50000000000000 else
    if i = 4 then 21732893/200000000000000 else
    if i = 5 then 158906201/125000000000000 else
    0

theorem table : Gale.Table kernel (5163/5120) (470339/400000) (5148817/1000000) (13/5) 5 (126712132/6103515625) := by
  refine Gale.table (u:=prices) ?_ (by norm_num [Finset.sum_range_succ,prices])
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5

theorem routing : Transit 128 80 5 (5163/5120) ((1753921047436/1000000000000)+(13/5)) (8161367099468/1000000000000)
    ((246107/200000)+(13/5)) (5236317/1000000) ((5303/2000)-(13/5))
    (7/128) (7/80) (7) (753137524867/250000000000) (9525101/1000000) where
  bank := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,(434593/1000000),?_,?_⟩ <;> norm_num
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

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.table
#print axioms Kasumi.Grid.Deep.Tide.Inlet.routing
