import DeepFloorChannel

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Cert

/-- The signed ramp increments are stored as differences of naturals, in units
of 1/D. Capacities, torus rates and the mean profile are in units of 1/S. -/
structure Slate where
  S : ℕ
  D : ℕ
  X : Bool → ℕ → ℕ
  Y : Bool → ℕ → ℕ
  R : Bool → ℕ
  T : Bool → ℕ
  M : Bool → ℕ
  Q : Bool → ℕ
  rawH : Bool → ℕ
  rawV : Bool → ℕ
  lengths : ℕ → ℕ
  bound : Bool → ℕ → ℕ
  n : ℕ
  F : ℕ → ℕ
  z : ℕ

namespace Slate
variable (E : Slate)

def plan : Plan where
  X j t := ((E.X j t:ℝ)-E.Y j t)/E.D
  R j := (E.R j:ℝ)/E.S
  T j := (E.T j:ℝ)/E.S
  M j := (E.M j:ℝ)/E.S
  rawH j := (E.rawH j:ℝ)/E.S
  rawV j := (E.rawV j:ℝ)/E.S
  guide j := mapGuide E.lengths (E.bound j) E.S
  n := E.n
  F x := (E.F x:ℝ)/E.S
  z := (E.z:ℝ)/E.S

def pressure (j : Bool) := (E.Q j:ℝ)/E.S

def base (U : ℕ → ℕ) (x : ℕ) := acc (fun i => U i * Tide.reach i x) 28
def sum2 (U : ℕ → ℕ) (x : ℕ) := acc (fun i => U i * Train.area2 i x) 28
def dif (U : ℕ → ℕ) (x : ℕ) := acc (fun i => if active i x then U i else 0) 28

def up (x : ℕ) := sum2 (E.X true) x + sum2 (E.X false) x
def down (x : ℕ) := sum2 (E.Y true) x + sum2 (E.Y false) x
def area (x : ℕ) := E.up x - E.down x

def tilt (j : Bool) (x : ℕ) := base (E.X j) x - base (E.Y j) x
def slope (j : Bool) (x : ℕ) := delta (dif (E.X j) x) (dif (E.Y j) x)
def net (x : ℕ) := E.tilt true x + E.tilt false x

def reserve (j : Bool) (x : ℕ) := acc (fun i =>
  if active i x then delta (E.X j i) (E.Y j i) *
    Cert.reach E.lengths (E.bound j) (E.rawH j) 80 (Tide.reach i x) E.n else 0) 28

def hor (j : Bool) (x : ℕ) := E.tilt j x * E.R j + E.reserve j x
def ver (j : Bool) (x : ℕ) := E.tilt j (x+1) * E.T j + E.slope j x * E.M j

def H (x : ℕ) := E.hor true x + E.hor false x
def V (x : ℕ) := E.ver true x + E.ver false x
def U (x : ℕ) := E.tilt true x*E.M true + E.tilt false x*E.M false
def L (x : ℕ) := E.tilt true x*E.Q true + E.tilt false x*E.Q false
def Z := E.D*E.S
def value (x : ℕ) := E.F x * E.D
def rim (x : ℕ) := E.z * E.area x - 2*E.value x
def span (x : ℕ) := delta (E.z*E.net (x+1)+E.value x) (E.value (x+1))

def live (x : ℕ) :=
  decide (base (E.Y true) x ≤ base (E.X true) x) &&
  decide (base (E.Y false) x ≤ base (E.X false) x)

def testX (x : ℕ) :=
  E.live x && E.live (x+1) &&
  decide (E.down x ≤ E.up x) &&
  decide (E.net (x+1) ≤ E.D) &&
  decide (E.value x + E.H x ≤ E.Z) &&
  decide (2*E.value x ≤ E.z*E.area x) &&
  decide (224*E.rim x+E.U x ≤ 64*E.Z) &&
  decide (112*E.rim x+32*(E.value x+E.H x)+E.U x ≤ 64*E.Z) &&
  decide (2*E.L x+E.H x ≤ E.Z+E.value x) &&
  decide (112*E.rim x+32*(2*E.L x+E.H x)+E.U x ≤ 64*E.Z+32*E.value x) &&
  decide (791*E.span x+2*E.V x ≤ 2*E.Z)
end Slate

end Kasumi.Grid.Deep.Tide
