import BuriedWeakGauss
import BuriedWeakTest

/-! Test functions are evaluated in laboratory coordinates. Radial parameters on opposite half-cells have opposite orientations. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
variable {J : Set ℝ} (D c r : ℝ) (φ : Test) (t x : ℝ)

def localX : Jet J := con r*space
def labX : Jet J := con c+con D*clock+localX r
def lab := c+D*t+r*x
def radial (U : Jet J) := pull (Subset.refl J) U (localX r)
def probe : Jet J := pull (subset_univ J) φ (labX D c r)

theorem radial_val (U : Jet J) : (radial r U).val t x = U.val t (r*x) := rfl
theorem radial_dt (U : Jet J) : (radial r U).dt t x = U.dt t (r*x) := by
  rw [radial,pull_dt,localX,val_mul,dt_mul]
  simp [con,space]
theorem radial_dx (U : Jet J) : (radial r U).dx t x = U.dx t (r*x)*r := by
  rw [radial,pull_dx,localX,val_mul,dx_mul]
  simp [con,space]

theorem probe_val : (probe (J:=J) D c r φ).val t x = φ.val t (lab D c r t x) := rfl
theorem probe_dt : (probe (J:=J) D c r φ).dt t x =
    φ.dt t (lab D c r t x)+φ.dx t (lab D c r t x)*D := by
  rw [probe,pull_dt,labX,dt_add,dt_add,dt_mul,localX,dt_mul]
  simp [lab,val_add,val_mul,con,clock,space]
theorem probe_dx : (probe (J:=J) D c r φ).dx t x = φ.dx t (lab D c r t x)*r := by
  rw [probe,pull_dx,labX,dx_add,dx_add,dx_mul,localX,dx_mul]
  simp [lab,val_add,val_mul,con,clock,space]

def weighed (A : Jet J) := radial r A * probe D c r φ
def current (B : Jet J) := con r * weighed D c r φ B

theorem weighed_val (A : Jet J) :
    (weighed D c r φ A).val t x = A.val t (r*x)*φ.val t (lab D c r t x) := rfl

theorem weighted_derivative (A B : Jet J) (hr : r^2=1) :
    (weighed D c r φ A).dt t x+(current D c r φ B).dx t x =
    A.val t (r*x)*φ.dt t (lab D c r t x) +
    (B.val t (r*x) + D*A.val t (r*x))*φ.dx t (lab D c r t x) +
    (A.dt t (r*x)+B.dx t (r*x))*φ.val t (lab D c r t x) := by
  simp only [current,weighed,dt_mul,dx_mul,probe_dt,probe_dx,probe_val,
    radial_dt,radial_dx,radial_val,con,zero_mul,zero_add]
  linear_combination
    (B.dx t (r*x)*φ.val t (lab D c r t x)+B.val t (r*x)*φ.dx t (lab D c r t x))*hr

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.radial_val
#print axioms Kasumi.BuriedWeak.radial_dt
#print axioms Kasumi.BuriedWeak.radial_dx
#print axioms Kasumi.BuriedWeak.probe_val
#print axioms Kasumi.BuriedWeak.probe_dt
#print axioms Kasumi.BuriedWeak.probe_dx
#print axioms Kasumi.BuriedWeak.weighed_val
#print axioms Kasumi.BuriedWeak.weighted_derivative
