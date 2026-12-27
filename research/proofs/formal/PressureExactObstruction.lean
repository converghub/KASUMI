import PressureExactExamples

/-! A rational symmetric affine pencil with a unique irrational feasible point. The rational-attainment theorem cannot be justified by one-dimensional semidefinite feasibility alone. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork

def unrestricted (t : ℝ) := ∀ i j k m : ℝ,
  0 ≤ (i^2+2*t*i*j+j^2/2) + (t*k^2+k*m+t*m^2/2)

theorem singleton_pencil (t : ℝ) : unrestricted t ↔ t=Real.sqrt 2/2 := by
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hpos := Real.sqrt_nonneg 2
  constructor
  · intro h
    have ht : 0<t := by linarith only [h 0 0 1 (-1)]
    have hh : 2*t^2≤1 := by linarith only [h (-t) 1 0 0]
    have hj : 0 ≤ t*(2*t^2-1) := by linarith only [h 0 0 1 (-2*t)]
    have he : 2*t^2=1 :=
      le_antisymm hh (sub_nonneg.mp (nonneg_of_mul_nonneg_right hj ht))
    nlinarith only [he,h₂,ht,hpos]
  intro ht i j k m
  have he : t^2=1/2 := by rw [ht,div_pow,h₂]; norm_num
  have h₀ : 0≤t := by rw [ht]; positivity
  have ha : i^2+2*t*i*j+j^2/2=(i+t*j)^2 := by
    linarith only [congrArg (· * j^2) he]
  have hb : t*k^2+k*m+t*m^2/2=t*(k+t*m)^2 := by
    linarith only [congrArg (· * (2*k*m+t*m^2)) he]
  rw [ha,hb]
  exact add_nonneg (sq_nonneg _) (mul_nonneg h₀ (sq_nonneg _))

theorem irrational_feasible :
    (∃ t ∈ Domain, unrestricted t) ∧ ¬ ∃ q : ℚ, unrestricted q := by
  have ht := Real.sqrt_nonneg 2
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  refine ⟨⟨Real.sqrt 2/2,⟨by positivity,by nlinarith only [ht,h₂]⟩,
    (singleton_pencil _).mpr rfl⟩,?_⟩
  rintro ⟨q,hq⟩
  have hi : Irrational (Real.sqrt 2/2) := by
    simpa only [Rat.cast_ofNat] using
      irrational_sqrt_two.div_ratCast (by norm_num : (2:ℚ)≠0)
  exact hi.ne_rat q ((singleton_pencil _).mp hq).symm

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.singleton_pencil
#print axioms Kasumi.PressureExact.irrational_feasible
