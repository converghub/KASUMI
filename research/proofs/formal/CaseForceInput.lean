import CaseForceWrite
import WallLedgerIntegers

/-! Exact lattice certificate. All velocities, jumps and conductances
are in integer units. We use no high-precision linear algebra oracle. -/
noncomputable section
namespace Kasumi.CaseForce
open Kasumi.PressureWork Kasumi.WallLedger

structure Input (V E : Type*) where
  inc : Incidence V E
  w : E → ℤ
  u : E → ℤ
  v : E → ℤ
  change : E → ℤ
  l : E → ℤ
  b : V → ℤ
  p : V → ℤ
  z : V → ℤ
  h : E → ℤ
  m : E → ℤ

variable {V E I : Type*}
def vec (a : I → ℤ) : Vec I := fun i => a i
variable (c : Input V E)
def valid := ∀ e, (1:ℤ) ≤ c.w e
def model (hw : valid c) : Mesh V E where
  src := c.inc.src
  dst := c.inc.dst
  w := vec c.w
  s := 0
  pos e := by
    have h := hw e
    change 0 < (c.w e:ℝ)
    exact_mod_cast (show (0:ℤ) < c.w e by omega)
  nn _ := le_rfl

def difference (p : V → ℤ) (e : E) := p (c.inc.dst e)-p (c.inc.src e)
def pred (e : E) := c.u e-c.w e * difference c c.p e
def loadL (e : E) := c.w e * (c.l e-difference c c.z e)
def writeDiff (e : E) := c.change e-(c.v e-c.u e)
variable (hw : valid c)

theorem pred_rule : vec (pred c) = vec c.u-J (model c hw) (vec c.p) := by
  ext i
  simp [pred,difference,mem_J,grad,model,vec]

theorem load_rule : vec (loadL c) = W (model c hw) (vec c.l) - J (model c hw) (vec c.z) := by
  ext i
  simp [loadL,difference,mem_W,mem_J,grad,model,vec,mul_sub]

theorem diff_rule :
    vec (writeDiff c) = vec c.change-(vec c.v-vec c.u) := by
  ext i
  simp [vec,writeDiff]

variable [Fintype E]
theorem polar_Z (x y : E → ℤ) : dot E (vec x) (vec y) = (gram x y:ℝ) := by
  simp [gram,dot_sum,vec]

theorem integer_cap (x : E → ℤ) : sqN (R (model c hw)) (vec x) ≤ (gram x x:ℝ) := by
  rw [←polar_Z]
  change _ ≤ sqN (fun _ => (1:ℝ)) (vec x)
  rw [sq_sum,sq_sum]
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h : 1 ≤ (model c hw).w e := by
    change 1 ≤ (c.w e:ℝ)
    exact_mod_cast hw e
  exact inv_le_one_of_one_le₀ h

def installed := gram c.l (writeDiff c)
def centerZ := gram c.l (c.v-pred c) + gram (difference c c.z) c.h
def radiusZ := gram c.h c.h * gram c.m c.m

variable [DecidableEq V]

theorem divergence_Z (x : E → ℤ) : B (model c hw) (vec x) = vec (netZ c.inc x) := by
  funext i
  simp only [net,vec,netZ,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_ite,
    Int.cast_one,Int.cast_zero,degreeWeight,model]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : c.inc.src e = i <;> by_cases ht : c.inc.dst e = i <;> simp [hs,ht]

def checks := (∀ i, netZ c.inc c.h i = netZ c.inc (pred c) i - c.b i) ∧
    (∀ i, netZ c.inc c.m i = netZ c.inc (loadL c) i)

theorem primal (h : checks c) :
    B (model c hw) (vec c.h) = B (model c hw) (vec (pred c)) - vec c.b := by
  rw [divergence_Z,divergence_Z]
  ext i
  simp [vec,h.1 i]

theorem dual_load (h : checks c) :
    B (model c hw) (vec c.m) = B (model c hw) (W (model c hw) (vec c.l)) -
    B (model c hw) (J (model c hw) (vec c.z)) := by
  rw [←map_sub,←load_rule,divergence_Z,divergence_Z,funext h.2]

end Kasumi.CaseForce
#print axioms Kasumi.CaseForce.pred_rule
#print axioms Kasumi.CaseForce.load_rule
#print axioms Kasumi.CaseForce.diff_rule
#print axioms Kasumi.CaseForce.polar_Z
#print axioms Kasumi.CaseForce.integer_cap
#print axioms Kasumi.CaseForce.divergence_Z
#print axioms Kasumi.CaseForce.primal
#print axioms Kasumi.CaseForce.dual_load
