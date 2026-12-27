import BuriedField
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def thin (t : ℝ) := (max (1/2) (1+t))⁻¹
def amp (t : ℝ) := √(1-8*t)
theorem thin_pos (t : ℝ) : 0 < thin t :=
  inv_pos.mpr (lt_max_of_lt_left (by norm_num))

def ambient (r : ℝ) : Field where
  ρ := thin
  p := 1
  density := thin_pos
  pressure := zero_lt_one
  u := fun t x => thin t*(x-2*r)
  v := fun _ _ => 0
  a := amp
  ux := fun t _ => thin t
  vx := fun _ _ => 0
  da := fun t => -4/amp t

variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

theorem density_thin (ht : 0 ≤ t) : thin t = (1+t)⁻¹ := by
  exact congrArg (fun q : ℝ => q⁻¹) (max_eq_right (by linarith only [ht] : 1/2 ≤ 1+t))

theorem reciprocal (ht : 0 ≤ t) : thin t*(1+t)=1 := by
  rw [density_thin ht,inv_mul_cancel₀ (by linarith)]

theorem density_change (ht : 0 ≤ t) : HasDerivAt thin (-thin t*thin t) t := by
  have he := ((hasDerivAt_id' t).const_add (1:ℝ)).inv (by change (1:ℝ)+t ≠ 0; linarith)
  have h' : -thin t*thin t = -(1:ℝ)/(1+t)^2 := by
    rw [density_thin ht,neg_mul,← sq,inv_pow,neg_div,one_div]
  rw [h']
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show -(1:ℝ)/2 < t by linarith)] with z hz
  exact congrArg (fun q : ℝ => q⁻¹) (max_eq_right (by linarith only [hz] : 1/2 ≤ 1+z))

include ht
theorem positive_amp : 0 < 1-8*t ∧ 0 < amp t := by
  have hh : 0 < 1-8*t := by linarith only [ht.2,window_lt a]
  exact ⟨hh,sqrt_pos_of_pos hh⟩

theorem square_amp : amp t^2 = 1-8*t := sq_sqrt (positive_amp ht).1.le

theorem slip_change : HasDerivAt amp (-4/amp t) t := by
  convert ((((hasDerivAt_id' t).const_mul (8:ℝ)).const_sub 1).sqrt
    (positive_amp ht).1.ne') using 1
  unfold amp
  ring

theorem law_thin : coeff (amp t)*(amp t)^2 = 4*thin t := by
  have he : clip (amp t) = 1-8*t := by
    rw [clip,square_amp ht,min_eq_right (by linarith only [ht.1]),
      max_eq_right (by linarith only [ht.2,window_lt a])]
  rw [coeff,he,square_amp ht,density_thin ht.1]
  have hu := (positive_amp ht).1
  have hh : 0 < 1+t := by linarith only [ht.1]
  rw [show 9-(1-8*t)=8*(1+t) by ring]
  field_simp
  ring

theorem ambient_local (r x : ℝ) : Local (ambient r) t x := by
  constructor <;> simp only [ambient]
  · exact density_change ht.1
  · convert (density_change ht.1).mul_const (x-2*r) using 1
    ring
  · rw [mul_zero]
    exact hasDerivAt_const _ _
  · exact slip_change ht
  · simpa using ((hasDerivAt_id' x).sub_const (2*r)).const_mul (thin t)
  · exact hasDerivAt_const _ _
  · apply mul_right_cancel₀ (positive_amp ht).2.ne'
    rw [mul_assoc,div_mul_cancel₀ _ (positive_amp ht).2.ne']
    linear_combination law_thin ht
  · rw [law_thin ht, mul_one]

end Kasumi.Buried
#print axioms Kasumi.Buried.thin_pos
#print axioms Kasumi.Buried.density_thin
#print axioms Kasumi.Buried.reciprocal
#print axioms Kasumi.Buried.density_change
#print axioms Kasumi.Buried.positive_amp
#print axioms Kasumi.Buried.square_amp
#print axioms Kasumi.Buried.slip_change
#print axioms Kasumi.Buried.law_thin
#print axioms Kasumi.Buried.ambient_local
