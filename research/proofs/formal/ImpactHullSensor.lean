import ImpactHullChart

/-! Fixed indexed thermal observations, signed mesh discrepancies and all eight target quantities. Only the drag coefficient needs a transcendental enclosure. -/
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

variable {x z : Heat} {T : ℝ} {n p : ℕ}


inductive Atom
  | scan (i : Fin 5)
  | delta (d : Grid)
  | slot (d : Grid) (i : Fin 8)

noncomputable def value (T : ℝ) (x : Heat) : Atom → ℝ
  | .scan i => LensExact.simulate (LensExact.embed (LensExact.geometry LensExact.broad)) 3 x i
  | .delta d => sumError (lift (meshStep T d.n) d.m d.n d.j x)
  | .slot d i => lift (meshStep T d.n) d.m d.n d.j x i

noncomputable def factor (T : ℝ) : Atom → ℝ
  | .scan _ => 0
  | .delta d => net (meshStep T d.n) d.n d.j
  | .slot d i =>
    if i = 6 then speed (meshStep T d.n) d.n
    else if i = 7 then damping (meshStep T d.n) d.n d.j else 0

def window (a b c l : ℚ) : Fin 5 → ℚ :=
  ![1,1+3*a,(1+3*b)/7+(1+3*c),2*(1+3*b)/7+(1+3*c),1+3*l]

def scanRow : Fin 5 → Fin 5 → ℚ :=
  ![window 0 0 0 0,window 1 1 1 1,window (27/40) (423/1000) (16677/35000) 0,
    window (11/40) (2179/5000) (17527/35000) 0,window (19/40) (2147/2500) 0 0]

def spatial (d : Grid) : Fin 5 → ℚ :=
  ![0,0,-(1/(d.m:ℚ)^2)/14,-3*(1/(d.m:ℚ)^2)/28,0]

def temporal (d : Grid) : Fin 5 → ℚ :=
  ![0,0,0,1/(d.m:ℚ)^2/d.n/28,0]

def ledger (d : Grid) : Fin 8 → Fin 5 → ℚ :=
  ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1/7,2/7,0],![0,0,1,1,0],![0,0,0,0,1],
    spatial d,temporal d,0]

def base : Atom → Fin 5 → ℚ
  | .scan i => scanRow i
  | .delta d => spatial d + temporal d
  | .slot d i => ledger d i

def row {K : Type} [Field K] (a : Atom) (z : K) (j : Fin 5) : K :=
  (base a j:K) + if j = 1 then z else 0

theorem row_cast (a : Atom) (z : ℚ) : liftV ℝ (row a z) = row a (z:ℝ) := by
  ext j
  by_cases h : j = 1 <;> simp [row,liftV,h]

theorem row_mono {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : Atom) {u v : K} (h : u ≤ v) (j : Fin 5) : row a u j ≤ row a v j := by
  unfold row
  split <;> simp [h]

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.row_cast
#print axioms Kasumi.Impact.Port.Hull.row_mono
