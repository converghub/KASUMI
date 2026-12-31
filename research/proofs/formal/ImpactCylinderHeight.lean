import ImpactSurfaceConverse

/-! A global smooth graph with an exact circular arc on the open strip.
The cutoff flattens the graph before the square root meets its branch point. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled PhaseAffine Surface Filter
open scoped Topology

def radicand (R z : ℝ) : ℝ :=
  R^2 - (1 - Real.smoothTransition ((4*z^2 - R^2) / (2*R^2))) * z^2

def height (R z : ℝ) : ℝ := -1 - Real.sqrt (radicand R z)

theorem radicand_pos (R : ℝ) (hR : 0 < R) (z : ℝ) : 0 < radicand R z := by
  unfold radicand
  by_cases h : 2*R^2 ≤ 4*z^2 - R^2
  · rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr h)]
    simpa only [sub_self,zero_mul,sub_zero] using sq_pos_of_pos hR
  have he := Real.smoothTransition.nonneg ((4*z^2 - R^2) / (2*R^2))
  nlinarith only [not_le.mp h, sq_pos_of_pos hR, mul_nonneg he (sq_nonneg z)]

theorem height_lt (R : ℝ) (hR : 0 < R) (z : ℝ) : height R z < -1 :=
  sub_lt_self _ (Real.sqrt_pos.mpr (radicand_pos R hR z))

theorem height_smooth (R : ℝ) (hR : 0 < R) : ContDiff ℝ 2 (height R) := by
  have he : ContDiff ℝ 2 (fun z : ℝ =>
      Real.smoothTransition ((4*z^2 - R^2) / (2*R^2))) :=
    (Real.smoothTransition.contDiff (n := 2)).comp
      (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).div_const _)
  have ha : ContDiff ℝ 2 (radicand R) :=
    contDiff_const.sub ((contDiff_const.sub he).mul (contDiff_id.pow 2))
  exact contDiff_const.sub (ha.sqrt fun z => (radicand_pos R hR z).ne')

theorem core_pos (R : ℝ) (hR : 0 < R) (z : ℝ) (hz : |z| < R/2) : 0 < R^2 - z^2 := by
  have h : |z| < |R| := by rw [abs_of_pos hR]; linarith
  exact sub_pos.mpr (sq_lt_sq.mpr h)

theorem height_eq (R z : ℝ) (hz : |z| < R/2) :
    height R z = -1 - Real.sqrt (R^2 - z^2) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hz
  have h : 4*z^2 - R^2 ≤ 0 := by nlinarith only [sq_lt_sq' hl hr]
  rw [height,radicand,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg h (by positivity)),sub_zero,one_mul]

theorem circle (R : ℝ) (hR : 0 < R) (z : ℝ) (hz : |z| < R/2) :
    (height R z + 1)^2 + z^2 = R^2 := by
  rw [height_eq R z hz,show -1 - Real.sqrt (R^2 - z^2) + 1 =
    -Real.sqrt (R^2 - z^2) by ring,neg_sq,Real.sq_sqrt (core_pos R hR z hz).le]
  ring

theorem height_deriv (R : ℝ) (hR : 0 < R) (z : ℝ) (hz : |z| < R/2) :
    HasDerivAt (height R) (z / Real.sqrt (R^2 - z^2)) z := by
  have h := ((((hasDerivAt_id' z).pow 2).const_sub (R^2)).sqrt
    (core_pos R hR z hz).ne').const_sub (-1)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · norm_num
    ring
  exact (continuous_abs.continuousAt.eventually (eventually_lt_nhds hz)).mono
    fun t ht => height_eq R t ht

def sheet (R : ℝ) (hR : 0 < R) : Sheet where
  k := 1
  h := fun y => height R (y 2)
  smooth := (height_smooth R hR).comp (contDiff_apply ℝ ℝ 2)

theorem flat (R : ℝ) (hR : 0 < R) (y : Vec) (i : Axis) (hi : i ≠ 2) :
    d i (sheet R hR).h y = 0 := by
  have h := differentiate ((sheet R hR).smooth.of_le (by norm_num)) i y
  have e (t : ℝ) : (sheet R hR).h (perturbed i y t) = height R (y 2) := by
    simp [sheet,perturbed,Surface.step,Pi.single_apply,Ne.symm hi]
  simp only [e] at h
  exact h.unique (hasDerivAt_const _ _)

theorem stationary (R : ℝ) (hR : 0 < R) (y : Vec) : velocity (sheet R hR) y = 0 := by
  rw [velocity,flat R hR y 0 (by decide),zero_div]

theorem tangent (R : ℝ) (hR : 0 < R) (y : Vec) : unitNormal (sheet R hR) y 0 = 0 := by
  change unitNormal (sheet R hR) y ((sheet R hR).k.succAbove 0) = 0
  rw [unitNormal,conormal,ins_other,flat R hR y _ (by decide),neg_zero,zero_div]

theorem slope (R : ℝ) (hR : 0 < R) (y : Vec) (hy : |y 2| < R/2) :
    d 2 (sheet R hR).h y = y 2 / Real.sqrt (R^2 - (y 2)^2) := by
  have h := differentiate ((sheet R hR).smooth.of_le (by norm_num)) 2 y
  have e (t : ℝ) : (sheet R hR).h (perturbed 2 y t) = height R (y 2 + t) := by
    simp [sheet,perturbed,Surface.step]
  simp only [e] at h
  have hd : HasDerivAt (height R) (y 2 / Real.sqrt (R^2 - (y 2)^2)) (y 2 + 0) := by
    rw [add_zero]
    exact height_deriv R hR (y 2) hy
  exact h.unique ((hd.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (y 2))).congr_deriv
    (mul_one _))

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.radicand_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.height_lt
#print axioms Kasumi.Impact.Atlas.Cylinder.height_smooth
#print axioms Kasumi.Impact.Atlas.Cylinder.core_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.height_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.circle
#print axioms Kasumi.Impact.Atlas.Cylinder.height_deriv
#print axioms Kasumi.Impact.Atlas.Cylinder.flat
#print axioms Kasumi.Impact.Atlas.Cylinder.stationary
#print axioms Kasumi.Impact.Atlas.Cylinder.tangent
#print axioms Kasumi.Impact.Atlas.Cylinder.slope
