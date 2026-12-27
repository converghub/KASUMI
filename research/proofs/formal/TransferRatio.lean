import HigherCutoff

/-! Remove the two square roots in the cosine heat gap via a positive recurrence. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

def base (a : Range) := a.lo+3
def depthOf (a : Range) := (a.hi-a.lo)/4

theorem floor_pos (a : Range) : 0<base a := by
  unfold base
  linarith only [a.strong]

theorem width_nonneg (a : Range) : 0≤depthOf a :=
  div_nonneg (sub_nonneg.mpr a.valid) (by norm_num)

theorem product (a : Range) : depthOf a = weight a*root a := by
  have he := Buried.chart a (-1)
  have hf := Buried.chart a 1
  unfold denominator at he hf
  unfold span at he hf
  unfold depthOf
  linarith only [he,hf]

theorem low (a : Range) : base a=weight a*(1-root a)^2 := by
  have he := Buried.chart a 1
  unfold midpoint span denominator at he
  unfold base
  linarith only [he]

theorem depth_pos (h : a.lo<a.hi) : 0<depthOf a :=
  div_pos (sub_pos.mpr h) (by norm_num)

theorem ratio (h : a.lo<a.hi) :
    base a/depthOf a*root a=(1-root a)^2 := by
  have hw := weight_pos a
  have hr := root_pos a h
  rw [low,product]
  field_simp
  ring

theorem factor (h : a.lo<a.hi) :
    base a*(base a/depthOf a+4)*root a=scale a*(1-root a^2) := by
  have hr := ratio h
  rw [mul_assoc,add_mul,hr,low,scale]
  ring

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.floor_pos
#print axioms Kasumi.Buried.Moment.Higher.Transfer.width_nonneg
#print axioms Kasumi.Buried.Moment.Higher.Transfer.product
#print axioms Kasumi.Buried.Moment.Higher.Transfer.low
#print axioms Kasumi.Buried.Moment.Higher.Transfer.depth_pos
#print axioms Kasumi.Buried.Moment.Higher.Transfer.ratio
#print axioms Kasumi.Buried.Moment.Higher.Transfer.factor
