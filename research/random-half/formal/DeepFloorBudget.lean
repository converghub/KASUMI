import DeepFloorData
import DeepFloorWind
import DeepFloorInletTable
import DeepFloorOceanTable

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Chart
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

abbrev fee : ℝ := 349999/50000000

def family : Fleet record.plan 19 := by
  intro j
  cases j
  · exact Ocean.kernel
  exact Inlet.kernel

private def passInlet :
    Pass Inlet.kernel (8398437500/1000000000000) (1230535000000/1000000000000) (5236317000000/1000000000000) (2651500000000/1000000000000) (9525101000000/1000000000000) where
  n := 5
  a := 7/128
  b := 7/80
  B := 13/5
  D := 7
  C := 753137524867/250000000000
  F := 126712132/6103515625
  pos := by norm_num
  free := by norm_num
  route := by convert Inlet.routing using 1 <;> norm_num
  table := by
    rw [show (1:ℝ)+8398437500/1000000000000=5163/5120 by norm_num,
      show (1230535000000/1000000000000:ℝ)-7/128=470339/400000 by norm_num,
      show (5236317000000/1000000000000:ℝ)-7/80=5148817/1000000 by norm_num]
    exact Inlet.table

private def passOcean :
    Pass Ocean.kernel (8398437500/1000000000000) (2267906000000/1000000000000) (2683913000000/1000000000000) (257100000000/1000000000000) (5311976000000/1000000000000) where
  n := 5
  a := 5/128
  b := 1/16
  B := 1/10
  D := 5
  C := 351496985933/250000000000
  F := 176995273/9765625000
  pos := by norm_num
  free := by norm_num
  route := by convert Ocean.routing using 1 <;> norm_num
  table := by
    rw [show (1:ℝ)+8398437500/1000000000000=5163/5120 by norm_num,
      show (2267906000000/1000000000000:ℝ)-5/128=4457687/2000000 by norm_num,
      show (2683913000000/1000000000000:ℝ)-1/16=2621413/1000000 by norm_num]
    exact Ocean.table

def budget : ∀ j, Pass (family j) record.plan.z
    (record.plan.R j) (record.plan.T j) (record.pressure j) (record.plan.M j) := by
  intro j
  cases j
  · exact passOcean
  exact passInlet

theorem modest : price family budget 20 ≤ fee := by
  have hv := show Real.exp (-(19)) ≤ (11205687/2000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have ht := show Real.exp (-(20)) ≤ (2061181/1000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  rw [price,Fintype.sum_bool]
  change 2 * (((128:ℕ):ℝ)*((80:ℕ):ℝ)*4*((294/1000)*Real.exp (-19)) +
    ((26:ℕ):ℝ)*128*5*4*Real.exp (-20)) +
    ((126712132/6103515625)/(7)+(176995273/9765625000)/(5)) ≤ fee
  norm_num [fee] at hv ht ⊢
  linarith only [hv,ht]

end Kasumi.Grid.Deep.Tide.Chart
#print axioms Kasumi.Grid.Deep.Tide.Chart.modest
