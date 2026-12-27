import PressureScanTotal

/-! Polynomial bands on a rational matrix pencil. Only monotonicity on the feasible subset will be required. -/
namespace Kasumi.Condition
open Cut Fiber

structure Band where
  p : Pol
  lo : ℚ
  hi : ℚ
  deriving Repr

def Holds (b : Band) (x : ℝ) := E b.p x ∈ Set.Icc (b.lo:ℝ) (b.hi:ℝ)
def Allow (L : System n) (S : List Band) (x : ℝ) :=
  Fits L x ∧ ∀ b ∈ S, Holds b x
def RightWay (L : System n) (S : List Band) :=
  ∀ b ∈ S, AntitoneOn (E b.p) {x | Fits L x}

def scanQ (x : ℚ) : List Band → Ordering
  | [] => .eq
  | b::S =>
    let u := Q b.p x
    if b.hi<u then .lt else if u<b.lo then .gt else scanQ x S

noncomputable def scanR (x : ℝ) : List Band → Ordering
  | [] => .eq
  | b::S =>
    let u := E b.p x
    if b.hi<u then .lt else if u<b.lo then .gt else scanR x S

def route (L : System n) (S : List Band) (x : ℚ) :=
  match PressureScan.checkAll L x with
  | .lt => Ordering.lt
  | .gt => .gt
  | .eq => scanQ x S

noncomputable def routeR (L : System n) (S : List Band) (x : ℝ) :=
  match group (L.map lr) x with
  | .lt => Ordering.lt
  | .gt => .gt
  | .eq => scanR x S

theorem scan_cast (x : ℚ) (S : List Band) : scanR x S=scanQ x S := by
  induction S with
  | nil => rfl
  | cons b S ih => simp only [scanR,scanQ,←Q_cast,Rat.cast_lt,ih]

theorem route_cast (L : System n) (S : List Band) (x : ℚ) : routeR L S x=route L S x := by
  rw [routeR,group_real,←PressureScan.same_check,route,scan_cast]

theorem search_cast (L : System n) (S : List Band) (upper : Bool) (k : ℕ) (I : Box ℚ) :
    bisect (routeR L S) upper k (br I)=br (bisect (route L S) upper k I) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bisect,ih,bisect,mid_real,route_cast]
    split <;> rfl

end Kasumi.Condition
#print axioms Kasumi.Condition.scan_cast
#print axioms Kasumi.Condition.route_cast
#print axioms Kasumi.Condition.search_cast
