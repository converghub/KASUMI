import ImpactHeat
import ImpactSolid

/-! Linear and compressive load curves share an affine squared impedance.
The origin and the linear case are included throughout. -/
noncomputable section
namespace Kasumi.Impact
open Set

structure Load where
  C : ℝ
  B : ℝ
  pos : 0 < C
  slope : 0 ≤ B

namespace Fluid

def load (a : Fluid) : Load :=
  ⟨a.ρ*a.A,a.ρ*a.B,mul_pos a.density a.A_pos,(mul_pos a.density a.B_pos).le⟩

end Fluid

namespace Solid

def load (a : Solid.Material) : Load :=
  ⟨(Solid.impedance a)^2,0,pow_pos (Solid.impedance_pos a) _,le_rfl⟩

end Solid

variable (b : Load) {x y : ℝ}

namespace Load

def Z (x : ℝ) := Real.sqrt (b.C + b.B*x)
def v (x : ℝ) := x / b.Z x
def upper (u : ℝ) := b.B*u^2 + Real.sqrt b.C*u

theorem Z_pos (hx : 0 ≤ x) : 0 < b.Z x :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg b.pos (mul_nonneg b.slope hx))

theorem Z_sq (hx : 0 ≤ x) : (b.Z x)^2 = b.C + b.B*x :=
  Real.sq_sqrt (add_nonneg b.pos.le (mul_nonneg b.slope hx))

theorem Z_mono (h : x ≤ y) : b.Z x ≤ b.Z y :=
  Real.sqrt_le_sqrt (add_le_add_left (mul_le_mul_of_nonneg_left h b.slope) _)

theorem Zv (hx : 0 ≤ x) : b.Z x * b.v x = x := mul_div_cancel₀ _ (b.Z_pos hx).ne'

theorem cont : ContinuousOn b.v (Ici 0) := by
  unfold v
  exact continuousOn_id.div (by unfold Z; fun_prop) (fun _ hx => (b.Z_pos hx).ne')

theorem zero : b.v 0 = 0 := by simp [v]

theorem positive (hx : 0 < x) : 0 < b.v x := div_pos hx (b.Z_pos hx.le)

theorem nonneg (hx : 0 ≤ x) : 0 ≤ b.v x := div_nonneg hx (b.Z_pos hx).le

theorem strict : StrictMonoOn b.v (Ici 0) := by
  intro x hx y hy h
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  rw [v,v,div_lt_div_iff₀ (b.Z_pos hx) (b.Z_pos hy)]
  have e : (x * b.Z y)^2 < (y * b.Z x)^2 := by
    rw [mul_pow,mul_pow,b.Z_sq hx,b.Z_sq hy]
    have k := mul_pos (sub_pos.mpr h)
      (add_pos_of_pos_of_nonneg (mul_pos b.pos (show 0 < y+x by linarith))
        (mul_nonneg b.slope (mul_nonneg hx hy)))
    linarith only [k]
  nlinarith [mul_pos (hx.trans_lt h) (b.Z_pos hx)]

theorem upper_pos {u : ℝ} (hu : 0 < u) : 0 < b.upper u :=
  add_pos_of_nonneg_of_pos (mul_nonneg b.slope (sq_nonneg u))
    (mul_pos (Real.sqrt_pos.mpr b.pos) hu)

theorem bracket {u : ℝ} (hu : 0 < u) : u ≤ b.v (b.upper u) := by
  have h := b.upper_pos hu
  rw [v,le_div_iff₀ (b.Z_pos h.le)]
  have e : (u * b.Z (b.upper u))^2 ≤ (b.upper u)^2 := by
    rw [mul_pow,b.Z_sq h.le]
    have t := mul_nonneg (mul_nonneg b.slope (Real.sqrt_nonneg b.C)) (pow_pos hu 3).le
    unfold upper
    nlinarith only [t,congrArg (fun c => u^2*c) (Real.sq_sqrt b.pos.le)]
  nlinarith

end Load

namespace Fluid

theorem load_Z (a : Fluid) (x : ℝ) : a.load.Z x = a.Z x := by
  simp [load,Load.Z,Z,K,mul_add,mul_assoc]

theorem load_v (a : Fluid) (x : ℝ) : a.load.v x = a.v x := by rw [Load.v,load_Z,v]

end Fluid

namespace Solid

theorem load_Z (a : Solid.Material) (x : ℝ) :
    (Solid.load a).Z x = Solid.impedance a := by
  simp [Solid.load,Load.Z,Real.sqrt_sq (Solid.impedance_pos a).le]

theorem load_v (a : Solid.Material) (x : ℝ) :
    (Solid.load a).v x = x / Solid.impedance a := by rw [Load.v,Solid.load_Z]

end Solid

end Kasumi.Impact
#print axioms Kasumi.Impact.Load.Z_pos
#print axioms Kasumi.Impact.Load.Z_sq
#print axioms Kasumi.Impact.Load.Z_mono
#print axioms Kasumi.Impact.Load.Zv
#print axioms Kasumi.Impact.Load.cont
#print axioms Kasumi.Impact.Load.zero
#print axioms Kasumi.Impact.Load.positive
#print axioms Kasumi.Impact.Load.nonneg
#print axioms Kasumi.Impact.Load.strict
#print axioms Kasumi.Impact.Load.upper_pos
#print axioms Kasumi.Impact.Load.bracket
#print axioms Kasumi.Impact.Fluid.load_Z
#print axioms Kasumi.Impact.Fluid.load_v
#print axioms Kasumi.Impact.Solid.load_Z
#print axioms Kasumi.Impact.Solid.load_v
