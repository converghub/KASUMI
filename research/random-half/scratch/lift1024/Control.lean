import DriftWitness

/-! Two controls for the same finite prior and observation window.
These only concern the indicated sufficient test. -/
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Profile.Control
open Large.Cert

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

def uniformCost (x : ℕ) :=
  let fee := denBill * 349999 / 50000000
  1868521769249163994000000000000000000 + 53749486613845441 * fee +
    2146767053684547 * fee * delta x 43

theorem uniform_scale : denBill * 349999 % 50000000 = 0 := by decide

theorem uniform_fails :
    verify 10240 5077 3725 1722 282 uniformCost
      74014424192224950000000000000000000 20751483960183690000000000000000000
      prior guess = false := by
  decide +kernel

theorem without_spread_fails :
    verify 10240 5077 3725 1722 282
      (cost 1868521769249163994000000000000000000 53749486613845441 2146767053684547)
      74014424192224950000000000000000000 0 prior guess = false := by
  decide +kernel

#print axioms uniform_scale
#print axioms uniform_fails
#print axioms without_spread_fails
end Kasumi.Grid.Deep.Tide.Profile.Control
