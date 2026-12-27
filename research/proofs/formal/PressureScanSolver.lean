import PressureScanHankel

namespace Kasumi.PressureScan
open Cut Finset
open Buried Buried.Hermite
variable (o : Data) {a : Buried.Range} (h : On o a)

def limitsQ : Cut.Box ℚ :=
  let rad := o.ε/(2*waitTime o*o.n)
  let c := newtonRow o o.n
  (max ((o.lo+3)^o.n) (c-rad), min ((o.hi+3)^o.n) (c+rad))

def heatQ (c : ℚ) :=
  4*o.t*(readQ o 1-5*o.n)+(64*o.t*newtonRow o (o.n-1))/c

def costQ :=
  64*o.t*newtonRow o (o.n-1)/((o.lo+3)^o.n)^2*((limitsQ o).2-(limitsQ o).1)

def roundsQ (η : ℚ) := Nat.log 2 ⌈costQ o/η⌉₊+1

def solve (k : ℕ) : Cut.Box ℚ :=
  let W := checkAll (matrices o)
  let I := limitsQ o
  let d := (Cut.bisect W true k I).2
  let c := (Cut.bisect W false k I).1
  (heatQ o d,heatQ o c)

def certify (η : ℚ) := solve o (roundsQ o η)
def rad (I : Cut.Box ℚ) := (I.2-I.1)/2

theorem ceil_rational (c : ℚ) : ⌈(c:ℝ)⌉₊=⌈c⌉₊ := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    exact_mod_cast Nat.le_ceil c
  rw [Nat.ceil_le]
  exact_mod_cast Nat.le_ceil (c:ℝ)

theorem radius_cast (I : Cut.Box ℚ) : radius (br I) = (rad I : ℝ) := by simp [br,Hermite.radius,rad]

include h
theorem coefficient_cast (j : ℕ) :
    (newtonRow o j : ℝ) = computed a o.n o.s (realRow o.raw) j := congrFun (row_exact o h) j

theorem heat_cast (c : ℚ) : (heatQ o c : ℝ) = heat a o.n o.s o.t (realRow o.raw) c := by
  simp [heatQ,heat,intercept,numerator,read_exact o h,coefficient_cast o h]

theorem limits_cast : br (limitsQ o) = start a o.n o.s o.ε (realRow o.raw) := by
  simp [br,limitsQ,coefficient_cast o h,h.1,h.2,lag_exact o h,start,left,Hermite.right,floorP,ceilingP,Hermite.slope]

theorem cost_cast : (costQ o : ℝ)=resolutionCost a o.n o.s o.t o.ε (realRow o.raw) := by
  have hl := congrArg Prod.fst (limits_cast o h)
  have hu := congrArg Prod.snd (limits_cast o h)
  simp only [br,start] at hl hu
  simp [costQ,hl,hu,h.1,coefficient_cast o h,resolutionCost,gain,numerator,floorP]

theorem depth_cast (η : ℚ) :
    roundsQ o η = depth (resolutionCost a o.n o.s o.t o.ε (realRow o.raw)) η := by
  rw [roundsQ,depth,←cost_cast o h,←Rat.cast_div,ceil_rational]

theorem solve_cast (k : ℕ) :
    br (solve o k) = enclosure a o.n o.s o.t o.ε (realRow o.raw) k := by
  rw [enclosure,find,find,←exact_system o h,←limits_cast o h,bisect_real,bisect_real]
  simp only [solve,br,same_check,heat_cast o h]

theorem certify_cast (η : ℚ) :
    br (certify o η) =
      enclosure a o.n o.s o.t o.ε (realRow o.raw)
        (depth (resolutionCost a o.n o.s o.t o.ε (realRow o.raw)) η) := by
  rw [certify,solve_cast o h,depth_cast o h]

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.ceil_rational
#print axioms Kasumi.PressureScan.radius_cast
#print axioms Kasumi.PressureScan.coefficient_cast
#print axioms Kasumi.PressureScan.heat_cast
#print axioms Kasumi.PressureScan.limits_cast
#print axioms Kasumi.PressureScan.cost_cast
#print axioms Kasumi.PressureScan.depth_cast
#print axioms Kasumi.PressureScan.solve_cast
#print axioms Kasumi.PressureScan.certify_cast
