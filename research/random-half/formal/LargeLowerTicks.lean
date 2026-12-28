import LargeLowerArithmetic
import LargeLowerLayout

/-! Integer tapers. The discrete primitive has twice the common denominator. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Cert
variable {w : ℕ} [NeZero w]

def interp (D : ℕ) (v : ℕ → ℕ) (k : ℕ) := (v k:ℝ)/D

def point (v : ℕ → ℕ) (w x : ℕ) :=
  let k := x/w
  let r := x%w
  (w-(r+1))*v k + (r+1)*v (k+1)
def height (v : ℕ → ℕ) (w x : ℕ) :=
  let k := x/w
  let r := x%w
  (w-r)*v k+r*v (k+1)+delta (v k) (v (k+1))*min r (w-r)
def area (v : ℕ → ℕ) (w x : ℕ) :=
  let k := x/w
  let r := x%w
  2*w^2*acc v k + (w*(w+1)+r*(2*w-r-1))*v k+r*(r+1)*v (k+1)

theorem point_eq (v : ℕ → ℕ) (D x : ℕ) :
    Window.point (interp D v) w x = (point v w x:ℝ)/D := by
  have hr := Nat.mod_lt x (NeZero.pos w)
  simp only [Window.point,Window.start,interp,point,Nat.cast_add,Nat.cast_sub
    (show x%w+1 ≤ w by omega),Nat.cast_mul,Nat.cast_one]
  ring

theorem height_eq (v : ℕ → ℕ) (D x : ℕ) :
    Window.height (interp D v) w x = (height v w x:ℝ)/D := by
  have hr := Nat.mod_lt x (NeZero.pos w)
  simp only [Window.height,Window.start,interp,height,Nat.cast_add,Nat.cast_sub hr.le,
    Nat.cast_mul,delta_cast,← sub_div,abs_div,Nat.abs_cast]
  ring

theorem area_eq (v : ℕ → ℕ) (D x : ℕ) :
    Window.primitive (interp D v) w x = (area v w x:ℝ)/(2*D) := by
  have hr := Nat.mod_lt x (NeZero.pos w)
  simp only [Window.primitive,Window.mesh,interp,area,acc_nat,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ 2*w-x%w by omega),Nat.cast_sub (show x%w ≤ 2*w by omega),
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Nat.cast_sum,← sum_div]
  ring

end Cert

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Cert.area_eq
#print axioms Kasumi.Grid.Large.Cert.height_eq
#print axioms Kasumi.Grid.Large.Cert.point_eq
