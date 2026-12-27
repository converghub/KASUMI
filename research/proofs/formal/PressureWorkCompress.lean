import PressureWorkMinimax

/-! Quadratic interpolation in pressure space. Mix the two pressures so their affine slopes cancel before the quadratic discount. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {z : Vec V}

variable (u : Vec E) (x y : Vec V)

theorem energy_mix (b : ℝ) :
    energy g (convex b x y)=(1-b)*energy g x+b*energy g y-b*(1-b)*energy g (x-y) := by
  rw [convex,energy_add,energy_scaled,energy_scaled,energy_sub,map_smul (A g),
    map_smul (dot V),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem error_mix (b : ℝ) :
    error g u p f (convex b x y)=(1-b)*error g u p f x+b*error g u p f y-
      b*(1-b)*energy g (x-y)/2 := by
  rw [error,error,error,value,energy_mix,convex,map_add (G g),map_smul (G g),
    map_smul (G g),map_add (dot E),map_smul,map_smul]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,value]
  ring

def crossWeight (a b : ℝ) := a/(a-b)
def crossValue (a b U Y : ℝ) := (a*Y-b*U)/(a-b)

theorem opposing {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    0 < crossWeight a b ∧ crossWeight a b < 1 := by
  have hp := sub_pos.mpr (hb.trans ha)
  exact ⟨div_pos ha hp,(div_lt_one hp).mpr (by linarith)⟩

theorem crossing_value {a b : ℝ} (ha : 0 < a) (hb : b < 0) (U Y : ℝ) :
    (1-crossWeight a b)*U+crossWeight a b*Y=crossValue a b U Y := by
  have hp := sub_pos.mpr (hb.trans ha)
  rw [crossWeight,crossValue]
  field_simp
  ring

theorem shifted_crossing {a b : ℝ} (ha : 0 < a) (hb : b < 0) (U Y : ℝ) :
    (1-crossWeight a b)*(U+a)+crossWeight a b*(Y+b)=crossValue a b U Y := by
  rw [crossing_value ha hb,crossValue,crossValue]
  ring

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.energy_mix
#print axioms Kasumi.PressureWork.error_mix
#print axioms Kasumi.PressureWork.opposing
#print axioms Kasumi.PressureWork.crossing_value
#print axioms Kasumi.PressureWork.shifted_crossing
