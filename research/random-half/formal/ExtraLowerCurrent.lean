import ExtraLowerDesign

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
namespace Design
variable {D : Design} {d e : ℝ} {p : ℕ}

abbrev Fleet (D : Design) (d : ℝ) := ∀ j, Kernel 128 64 (D.L.R j) (D.L.T j) d
abbrev Controls (K : Fleet D d) (A : Finset Tile) := ∀ j,
  Adjust ((K j).H.atEdge A) ((K j).V.atEdge A) (D.R j) (D.T j) (2*D.M j)
variable (K : Fleet D d) (A : Finset Tile) (J : Controls K A)


def ratio (D : Design) (A : Finset Tile) := drift 128 64 A.card / D.L.z

def Hmean (D : Design) (A : Finset Tile) (y x : ℕ) :=
  ratio D A*((1-Window.point D.L.Y 128 y)*D.wall x + Window.point D.L.Y 128 y * D.F x)

def Vmean (D : Design) (A : Finset Tile) (y x : ℕ) :=
  ratio D A*8*D.weight x*D.L.deviation y

def stream (y x : ℕ) := ∑ j, Bridge.swirl (J j) (D.L.X j) y x

def smoothH (y x : ℕ) := Hmean D A y x + Window.point D.L.Y 128 y *
  (∑ j, Window.lift (D.L.X j) (Layout.row K A j y) x) +
    (stream K A J (y+1) x-stream K A J y x)

def smoothV (y x : ℕ) := Vmean D A y x +
  (∑ j, Window.point (D.L.X j) 64 x * Window.lift D.L.Y (Layout.col K A j x) y) -
    (stream K A J y (x+1)-stream K A J y x)

variable (v : D.Valid)
include v

theorem ratio_mul : ratio D A * D.L.z = drift 128 64 A.card := div_mul_cancel₀ _ v.ypos.ne'

theorem ratio_le (hz : |drift 128 64 A.card| ≤ D.L.z) : |ratio D A| ≤ 1 := by
  rw [ratio,abs_div,abs_of_pos v.ypos]
  exact (div_le_one v.ypos).mpr hz

set_option maxHeartbeats 600000 in
theorem balance (y x : ℕ) :
    Hmean D A y (x+1) - Hmean D A y x + (Vmean D A (y+1) x - Vmean D A y x) =
      D.L.η*drift 128 64 A.card*D.L.path (x+1) -
      D.L.η*drift 128 64 A.card*D.L.path x +
      (drift 128 64 A.card*D.L.amp x*D.L.deviation (y+1) -
        drift 128 64 A.card*D.L.amp x*D.L.deviation y) := by
  have hy := D.L.deviation_step y
  rw [v.eta] at hy
  have hx := D.L.path_step x
  unfold Hmean Vmean wall weight
  rw [sub_eq_iff_eq_add.mp hy,sub_eq_iff_eq_add.mp hx,← ratio_mul A v,v.eta]
  ring

theorem flow_step (y x : ℕ) :
    smoothH K A J y (x+1)-smoothH K A J y x +
      (smoothV K A J (y+1) x-smoothV K A J y x) = D.L.obs A y x := by
  have he := Layout.field_step K A y x
  unfold smoothH smoothV
  unfold Layout.H Layout.V at he
  linarith only [balance A v y x,he]

omit v in
theorem stream_zero (x : ℕ) : stream K A J 0 x = 0 := by
  simp [stream,Bridge.swirl,Rim.zero]

omit v in
theorem stream_last (x : ℕ) : stream K A J 1024 x = 0 := by
  simp [stream,Bridge.swirl,Rim.last]

theorem west (y : ℕ) : smoothH K A J y 0 = 0 := by
  simp [smoothH,stream,Bridge.swirl,Bridge.blend,start,Hmean,wall,
    v.X0,v.F0,Layout.path,primitive_zero,Window.lift_zero]

theorem ends (x : ℕ) :
    smoothV K A J 0 x = 0 ∧ smoothV K A J 1024 x = 0 := by
  have hy : D.L.Y 0 = 0 := by rw [v.rim]; rfl
  have hh (j : Bool) : Window.lift D.L.Y (Layout.col K A j x) 1024 = 0 := by
    rw [v.rim,← Rim.basic (f:=Layout.col K A j x) ((K j).col A x),Rim.last]
  have h0 : D.L.deviation 0 = 0 := by simp [Layout.deviation,primitive_zero hy]
  simp [smoothV,stream_zero,stream_last,Window.lift_zero hy,hh,
    Vmean,h0,v.finalY]

end Design

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Design.balance
#print axioms Kasumi.Grid.Extra.Design.flow_step
#print axioms Kasumi.Grid.Extra.Design.west
#print axioms Kasumi.Grid.Extra.Design.ends
