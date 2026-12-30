import ImpactAtlasControl

/-! A spatial graph in a three-dimensional flow. Its parameters are time and the two remaining Cartesian coordinates. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

abbrev Function3 := Vec → ℝ
abbrev Current3 := Axis → Function3

def step (j : Axis) : Vec := Pi.single j 1
def d (j : Axis) (f : Function3) (x : Vec) := fderiv ℝ f x (step j)
def div (C : Current3) (x : Vec) := ∑ j, d j (C j) x
def action (C : Current3) (φ : Function3) (x : Vec) := ∑ j, C j x * d j φ x

structure Sheet where
  k : Axis
  h : Function3
  smooth : ContDiff ℝ 2 h

def graph (S : Sheet) : Graph := ⟨S.k.succ,S.h,S.smooth.of_le (by norm_num)⟩

theorem slope_smooth (S : Sheet) (j : Axis) : ContDiff ℝ 1 (d j S.h) :=
  (S.smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem mixed (S : Sheet) (x : Vec) (i j : Axis) :
    d i (d j S.h) x = d j (d i S.h) x := by
  have hh := S.smooth.contDiffAt (x := x)
  have hd := (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have a (u v : Axis) : d u (d v S.h) x =
      fderiv ℝ (fderiv ℝ S.h) x (step u) (step v) := by
    unfold d
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (step v) x)).fderiv]
    simp
  rw [a,a]
  exact hh.isSymmSndFDerivAt (by simp) _ _

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.slope_smooth
#print axioms Kasumi.Impact.Atlas.Surface.mixed
