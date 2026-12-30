import ImpactSurfaceVariation

/-! The isotropic specialization. Its potential is constant tension times the signed mean curvature with the sum convention. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable (S : Sheet)

def m2 (y : Vec) := 1 + (d 1 S.h y)^2 + (d 2 S.h y)^2
def jacobian (y : Vec) := Real.sqrt (m2 S y)
def slopeRatio (i : Axis) (y : Vec) :=
  if i = 0 then 0 else d i S.h y / jacobian S y
def curvature (y : Vec) := -div (slopeRatio S) y

theorem m2_pos (y : Vec) : 0 < m2 S y := by
  unfold m2
  positivity

theorem jacobian_pos (y : Vec) : 0 < jacobian S y := Real.sqrt_pos.mpr (m2_pos S y)

theorem jacobian_sq (y : Vec) : (jacobian S y)^2 = m2 S y :=
  Real.sq_sqrt (m2_pos S y).le

theorem m2_smooth : ContDiff ℝ 1 (m2 S) :=
  (contDiff_const.add ((slope_smooth S 1).pow 2)).add ((slope_smooth S 2).pow 2)

theorem jacobian_smooth : ContDiff ℝ 1 (jacobian S) :=
  (m2_smooth S).sqrt fun y => (m2_pos S y).ne'

theorem slopeRatio_smooth (i : Axis) : ContDiff ℝ 1 (slopeRatio S i) := by
  by_cases hi : i = 0
  · unfold slopeRatio
    simp [hi,contDiff_const]
  unfold slopeRatio
  simpa only [if_neg hi] using
    (slope_smooth S i).div (jacobian_smooth S) (fun y => (jacobian_pos S y).ne')

theorem area_rate (i : Axis) (y : Vec) :
    d i (jacobian S) y = ∑ j, slopeRatio S j y * d i (d j S.h) y := by
  have h₀ := (differentiate (slope_smooth S 1) i y).pow 2
  have h₁ := (differentiate (slope_smooth S 2) i y).pow 2
  have he : perturbed i y 0 = y := by simp [perturbed]
  rw [he] at h₀ h₁
  have h₂ := ((h₀.const_add 1).add h₁).sqrt (by rw [he]; exact (m2_pos S y).ne')
  apply (differentiate (jacobian_smooth S) i y).unique
  convert h₂ using 1
  rw [he,Fin.sum_univ_three]
  norm_num [slopeRatio,jacobian,m2,show (2:Axis) ≠ 0 by decide]
  ring

def isotropic (σ : ℝ) : Energy S where
  L := fun y => σ * jacobian S y
  P := fun i y => σ * slopeRatio S i y
  smooth := contDiff_const.mul (jacobian_smooth S)
  regular := fun i => contDiff_const.mul (slopeRatio_smooth S i)
  staticEnergy := by ext; simp [slopeRatio]
  rule := by
    intro i x
    have h := (differentiate (jacobian_smooth S) i x).const_mul σ
    have a := (differentiate (contDiff_const.mul (jacobian_smooth S)) i x).unique h
    rw [a,area_rate,Finset.mul_sum]
    simp only [mul_assoc]

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.m2_pos
#print axioms Kasumi.Impact.Atlas.Surface.jacobian_pos
#print axioms Kasumi.Impact.Atlas.Surface.jacobian_sq
#print axioms Kasumi.Impact.Atlas.Surface.m2_smooth
#print axioms Kasumi.Impact.Atlas.Surface.jacobian_smooth
#print axioms Kasumi.Impact.Atlas.Surface.slopeRatio_smooth
#print axioms Kasumi.Impact.Atlas.Surface.area_rate
