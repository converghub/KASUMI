import DeepFloorSafe
import DeepFloorTransit

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {D : Plan} {Q : Bool → ℝ} {d e : ℝ}


abbrev Fleet (D : Plan) (d : ℝ) := ∀ j, Kernel 128 80 (D.rawH j) (D.rawV j) d
def ratio (D : Plan) (A : Finset Place) := drift 128 80 A.card / D.z

abbrev Adjusted (K : Fleet D d) (A : Finset Place) (Q : Bool → ℝ) := ∀ j,
  Adjust (bias ((K j).H.atEdge A) (ratio D A * Q j))
    ((K j).V.atEdge A) (D.R j + Q j) (D.T j) (2*D.M j)

variable (K : Fleet D d) (A : Finset Place) (J : Adjusted K A Q)

def row (j : Bool) (y : ℕ) (x : Fin 80) := (K j).H.atEdge A (y,x)

def col (j : Bool) (x : ℕ) (y : Fin 128) := (K j).V.atEdge A (y,x)

def arc (j : Bool) (y x : ℕ) :=
  (D.X j).edge x * Rim.raise (fun i => (J j).ψ (i,x)) y

def currentH (j : Bool) (y x : ℕ) :=
  liftY y * (D.X j).current (row K A j y) x + (arc K A J j (y+1) x-arc K A J j y x)

def currentV (j : Bool) (y x : ℕ) :=
  (D.X j).edge (x+1) * Window.lift Rim.Y (col K A j x) y -
    (arc K A J j y (x+1)-arc K A J j y x)

theorem curl_step (j : Bool) (y x : ℕ) :
    currentH K A J j y (x+1)-currentH K A J j y x +
      (currentV K A J j (y+1) x-currentV K A J j y x) =
    liftY y * (D.X j).edge (x+1) * (signs A (y,x)-drift 128 80 A.card) := by
  have hx := (D.X j).current_step (row K A j y) x
  have hy := Window.lift_diff Rim.Y (col K A j x) ((K j).col A x) y
  have he : row K A j y ((x:Fin 80)+1) - row K A j y x +
      (col K A j x ((y:Fin 128)+1) - col K A j x y) =
      signs A (y,x)-drift 128 80 A.card := (K j).divergence A y x
  rw [← he]
  unfold currentH currentV liftY
  linarith only [congrArg (fun t => Window.point Rim.Y 128 y*t) hx,
    congrArg (fun t => (D.X j).edge (x+1)*t) hy]

theorem currentH_zero (j : Bool) (y : ℕ) : currentH K A J j y 0 = 0 := by
  have ht := (D.X j).at_zero (row K A j y)
  simp only [currentH,arc,ht.1,ht.2.2,zero_mul,mul_zero,sub_zero,add_zero]

theorem currentV_ends (j : Bool) (x : ℕ) :
    currentV K A J j 0 x = 0 ∧ currentV K A J j 1024 x = 0 := by
  unfold currentV arc
  rw [← Rim.basic (f:=col K A j x) ((K j).col A x),
      ← Rim.basic (f:=col K A j x) ((K j).col A x)]
  simp [Rim.zero,Rim.last]

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.curl_step
#print axioms Kasumi.Grid.Deep.Tide.currentV_ends
