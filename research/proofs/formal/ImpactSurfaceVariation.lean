import ImpactSurfaceSheet

/-! First-order graph energies independent of time, position and normal speed. Both isotropic and direction-dependent densities are allowed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

structure Energy (S : Sheet) where
  L : Function3
  P : Current3
  smooth : ContDiff ℝ 1 L
  regular : ∀ j, ContDiff ℝ 1 (P j)
  staticEnergy : P 0 = 0
  rule : ∀ i x, d i L x = ∑ j, P j x * d i (d j S.h) x

variable {S : Sheet}

def stress (E : Energy S) (i : Axis) : Current3 := fun j x =>
  (if j = i then E.L x else 0) - d i S.h x * E.P j x

def potential (E : Energy S) : Function3 := fun x => -div E.P x

def perturbed (j : Axis) (x : Vec) (t : ℝ) := x + t • step j

theorem differentiate {f : Function3} (h : ContDiff ℝ 1 f) (j : Axis) (x : Vec) :
    HasDerivAt (fun t => f (perturbed j x t)) (d j f x) 0 :=
  (h.differentiable le_rfl x).hasFDerivAt.hasLineDerivAt (step j)

theorem stress_smooth (E : Energy S) (i j : Axis) : ContDiff ℝ 1 (stress E i j) := by
  unfold stress
  have h := (slope_smooth S i).mul (E.regular j)
  by_cases e : j = i
  · simpa only [stress,if_pos e] using E.smooth.sub h
  simpa only [stress,if_neg e] using (contDiff_const (c := (0:ℝ))).sub h

theorem stress_rate (E : Energy S) (i j : Axis) (x : Vec) :
    d j (stress E i j) x = (if j = i then d i E.L x else 0) -
      (E.P j x * d i (d j S.h) x + d i S.h x * d j (E.P j) x) := by
  have h : HasDerivAt (fun t => if j = i then E.L (perturbed j x t) else 0)
      (if j = i then d i E.L x else 0) 0 := by
    by_cases e : j = i
    · subst j
      simpa only [if_true] using differentiate E.smooth i x
    simpa only [if_neg e] using hasDerivAt_const (0:ℝ) (0:ℝ)
  have hk := h.sub ((differentiate (slope_smooth S i) j x).mul (differentiate (E.regular j) j x))
  apply (differentiate (stress_smooth E i j) j x).unique
  convert hk using 1
  simp only [show perturbed j x 0 = x by simp [perturbed],mixed S x j i]
  ring

theorem divergence_stress (E : Energy S) (i : Axis) (x : Vec) :
    div (stress E i) x = d i S.h x * potential E x := by
  simp only [div,potential,stress_rate,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,E.rule,mul_neg,Finset.mul_sum]
  ring

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.differentiate
#print axioms Kasumi.Impact.Atlas.Surface.stress_smooth
#print axioms Kasumi.Impact.Atlas.Surface.stress_rate
#print axioms Kasumi.Impact.Atlas.Surface.divergence_stress
