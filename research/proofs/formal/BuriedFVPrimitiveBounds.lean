import BuriedFVStateBounds

/-! Per-phase propagation of mode errors through the primitive and conserved variables. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def thermalRadius (z d rz rd : ℝ) := (z^2*rz+d*rd)/2

variable {x y u v rz rd : ℝ}
variable (hz : ModeBound z x u rz) (hd : ModeBound d y v rd)
include hz hd
theorem primitive_bound (i : I) :
    |temp a α u v i - temp a α x y i| ≤ thermalRadius z d rz rd := by
  have hp := pow_le_pow_left₀ hz.pos hz.lower 2
  fin_cases i <;> norm_num [temp,mean,s,thermalRadius] <;>
    apply abs_le.mpr <;> constructor <;>
      linarith only [hd.lower,hd.radius,hp,hz.square]

theorem tilt_bound (i : I) :
    |tilt i*(mixed u v-mixed x y)| ≤ thermalRadius z d rz rd := by
  have hp := pow_le_pow_left₀ hz.pos hz.lower 2
  fin_cases i <;> norm_num [mixed,tilt,s,thermalRadius] <;>
    apply abs_le.mpr <;> constructor <;>
      linarith only [hd.lower,hd.radius,hp,hz.square]

omit hd in
theorem shift_bound (i : I) : |s i*(u-x)| ≤ z*rz := by
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.lower)]
  fin_cases i <;> norm_num [s] <;>
    linarith only [hz.radius,hz.lower]

theorem conservative_bound (i : I) :
    |energy a D B α u v L i - energy a D B α x y L i| ≤
      j i*density a*(|B| *(z*rz)+thermalRadius z d rz rd) := by
  have he : energy a D B α u v L i - energy a D B α x y L i =
      j i*density a*(B*(s i*(u-x))+tilt i*(mixed u v-mixed x y)) := by
    rw [linearE,linearE]
    ring
  have hm := (mul_pos (SlipShock.j_pos i) (density_pos a)).le
  rw [he,abs_mul,abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  apply (abs_add_le _ _).trans
  rw [abs_mul B]
  exact add_le_add (mul_le_mul_of_nonneg_left (shift_bound hz i) (abs_nonneg B))
    (tilt_bound hz hd i)

omit hd in
theorem flow_bound (i : I) (k : V) :
    |flow D B u i k-flow D B x i k| ≤ z*rz := by
  have h := shift_bound hz i
  rw [mul_sub] at h
  have hi := (abs_nonneg _).trans h
  fin_cases k
  · simpa [flow] using hi
  · simpa [flow] using h
  simpa [flow] using hi

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.primitive_bound
#print axioms Kasumi.BuriedFV.tilt_bound
#print axioms Kasumi.BuriedFV.shift_bound
#print axioms Kasumi.BuriedFV.conservative_bound
#print axioms Kasumi.BuriedFV.flow_bound
