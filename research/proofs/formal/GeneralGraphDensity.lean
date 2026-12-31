import GeneralCut
import ImpactAtlasKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Real.Sqrt

/-! Normalizing a moving coordinate graph for the interface laws.
The area weight uses only spatial derivatives. Time enters the speed
and the first component of the space-time conormal. -/
noncomputable section
namespace Kasumi.General.MovingGraph
open Coupled MeasureTheory Filter Set
open Impact.Atlas hiding Test
open scoped Topology

variable (g : Graph)

def slope (k : Slot) (y : Vec) : ℝ := dx k (level g) (face g y)

def jac (y : Vec) : ℝ := Real.sqrt (∑ j : Axis, (slope g j.succ y)^2)

def density (y : Vec) : ENNReal := ENNReal.ofReal (jac g y)

theorem slope_cont (k : Slot) : Continuous (slope g k) :=
  (normal_cont g k).comp (face_cont g)

theorem density_meas : Measurable (density g) :=
  (continuous_finset_sum _ (fun (j : Axis) _ =>
    (slope_cont g j.succ).pow 2)).sqrt.measurable.ennreal_ofReal

theorem jac_sq (y : Vec) : (jac g y)^2 = ∑ j : Axis, (slope g j.succ y)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem jac_pos (hn : g.n ≠ 0) (y : Vec) : 0 < jac g y := by
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq.mpr hn
  apply Real.sqrt_pos.mpr
  have h : 0 < (slope g j.succ y)^2 := by
    rw [hj, slope, transverse, one_pow]
    exact zero_lt_one
  exact h.trans_le (Finset.single_le_sum (f := fun i : Axis => (slope g i.succ y)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

def sideSign (c : Bool) : ℝ := if c then 1 else -1

def geometry : Geometry Bool Vec where
  zone := univ
  cell c := side g (sideSign c)
  surface := volume.withDensity (density g)
  point := face g
  minus _ := false
  plus _ := true
  normal y j := slope g j.succ y / jac g y
  speed y := -(slope g 0 y / jac g y)

theorem unit (hn : g.n ≠ 0) (y : Vec) :
    (∑ j, (geometry g).normal y j * (geometry g).normal y j) = 1 := by
  simp only [geometry, ← pow_two, div_pow, ← Finset.sum_div]
  rw [← jac_sq, div_self (pow_ne_zero _ (jac_pos g hn y).ne')]

theorem conormal (k : Slot) (y : Vec) :
    (geometry g).covector y k = slope g k y / jac g y := by
  induction k using Fin.cases with
  | zero => simp [Geometry.covector, geometry]
  | succ j => rfl

theorem cover :
    ∀ᵐ x ∂volume.restrict (geometry g).zone, ∃! c, x ∈ (geometry g).cell c := by
  change ∀ᵐ x ∂volume.restrict (univ : Set X), ∃! c, x ∈ side g (sideSign c)
  rw [Measure.restrict_univ]
  filter_upwards [full g] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨false, by simpa [sideSign, side] using h, ?_⟩
    rintro (_|_) hc
    · rfl
    · exact False.elim (lt_asymm h (by simpa [sideSign, side] using hc))
  · refine ⟨true, by simpa [sideSign, side] using h, ?_⟩
    rintro (_|_) hc
    · exact False.elim (lt_asymm h (by simpa [sideSign, side] using hc))
    · rfl

theorem cells_open (c : Bool) : IsOpen ((geometry g).cell c) :=
  side_open g (sideSign c)

def pull (k : Slot) (f : Scalar) (y : Vec) := slope g k y * f (face g y)

theorem pull_integrable (k : Slot) {f : Scalar} (t : Test (geometry g).zone f) :
    Integrable (pull g k f) volume :=
  ((slope_cont g k).mul (t.smooth.continuous.comp (face_cont g))).integrable_of_hasCompactSupport
    (face_support g t.compact).mul_left

theorem cancel_weight (hn : g.n ≠ 0) (k : Slot) (f : Bool → Scalar) (y : Vec) :
    (density g y).toReal • (geometry g).edge k f y =
      pull g k (f true) y - pull g k (f false) y := by
  rw [smul_eq_mul, density, ENNReal.toReal_ofReal (jac_pos g hn y).le,
    Geometry.edge, conormal, ← mul_assoc, mul_div_cancel₀ _ (jac_pos g hn y).ne', mul_sub]
  rfl

theorem density_finite : ∀ᵐ y ∂volume, density g y < ⊤ :=
  Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem edge_finite (hn : g.n ≠ 0) (k : Slot) {f : Bool → Scalar}
    (h : ∀ c, Test (geometry g).zone (f c)) :
    Integrable ((geometry g).edge k f) (geometry g).surface := by
  apply (integrable_withDensity_iff_integrable_smul' (density_meas g) (density_finite g)).mpr
  simp only [cancel_weight g hn]
  exact (pull_integrable g k (h true)).sub (pull_integrable g k (h false))

theorem edge_integral (hn : g.n ≠ 0) (k : Slot) {f : Bool → Scalar}
    (h : ∀ c, Test (geometry g).zone (f c)) :
    (∫ y, (geometry g).edge k f y ∂(geometry g).surface) =
      (∫ y, pull g k (f true) y) - (∫ y, pull g k (f false) y) := by
  change (∫ y, (geometry g).edge k f y ∂volume.withDensity (density g)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (density_meas g) (density_finite g)]
  simp only [cancel_weight g hn]
  exact integral_sub (pull_integrable g k (h true)) (pull_integrable g k (h false))

end Kasumi.General.MovingGraph
#print axioms Kasumi.General.MovingGraph.slope_cont
#print axioms Kasumi.General.MovingGraph.density_meas
#print axioms Kasumi.General.MovingGraph.jac_sq
#print axioms Kasumi.General.MovingGraph.jac_pos
#print axioms Kasumi.General.MovingGraph.unit
#print axioms Kasumi.General.MovingGraph.conormal
#print axioms Kasumi.General.MovingGraph.cover
#print axioms Kasumi.General.MovingGraph.cells_open
#print axioms Kasumi.General.MovingGraph.pull_integrable
#print axioms Kasumi.General.MovingGraph.cancel_weight
#print axioms Kasumi.General.MovingGraph.density_finite
#print axioms Kasumi.General.MovingGraph.edge_finite
#print axioms Kasumi.General.MovingGraph.edge_integral
