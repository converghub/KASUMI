import GeneralShockFlow

/-! Every compactly supported test admits a finite balance here. The
shock contributes strictly positive heat for every nonnegative test
positive at one event on the front. -/
noncomputable section
namespace Kasumi.General.Shock
open Coupled MeasureTheory
open Impact.Atlas hiding Test

variable (f : Profile) (s : ℝ) (q : Strength) {φ : Scalar}

theorem compression_zero (c : Bool) (x : X) : (flow f s q).compression c x = 0 := by
  simp [Flow.compression, point_eq, compression]

theorem visc_zero (b c : Bool) (x : X) : (flow f s q).visc b c x = 0 := by
  simp [Flow.visc, loss, point_eq, viscous]

theorem drag_zero (c : Bool) (x : X) : (flow f s q).drag c x = 0 := by
  simp [Flow.drag, dragAt, workAt, flow]

theorem slip_zero (y : Vec) : (flow f s q).slip y = 0 := by
  simp [Flow.slip, face_eq, pair, Face.Pair.slip]

theorem plane_integrable (t : Test (flow f s q).geo.zone φ)
    {g : Vec → ℝ} (hg : Continuous g) :
    (flow f s q).geo.areaOK φ g := by
  change Integrable (fun y => g y * φ (face (plane s) y))
    (MovingGraph.geometry (plane s)).surface
  rw [plane_surface]
  exact (hg.mul (t.smooth.continuous.comp (face_cont (plane s)))).integrable_of_hasCompactSupport
    (face_support (plane s) t.compact).mul_left

theorem shock_continuous : Continuous (flow f s q).shock := by
  have he : (flow f s q).shock = fun y => q.loss * f.a (face (plane s) y) := funext (shock f s q)
  rw [he]
  exact continuous_const.mul (f.smooth.continuous.comp (face_cont (plane s)))

theorem finite (t : Test (flow f s q).geo.zone φ) : FiniteHeat (flow f s q) φ where
  compression _ := by simp [compression_zero]
  drag _ := by simp [drag_zero]
  visc _ _ := by simp [visc_zero]
  press := by
    apply plane_integrable f s q t
    rw [show (flow f s q).press = _ from funext (press f s q)]
    exact continuous_const.mul (f.smooth.continuous.comp (face_cont (plane s)))
  shock := plane_integrable f s q t (shock_continuous f s q)
  slip := by simp [Geometry.areaOK, slip_zero]

theorem detected (t : Test (flow f s q).geo.zone φ) (hn : ∀ x, 0 ≤ φ x)
    {y : Vec} (hy : 0 < φ (face (plane s) y)) :
    0 < (flow f s q).geo.sheet φ (flow f s q).shock := by
  have hi := (finite f s q t).shock
  change Integrable (fun z => (flow f s q).shock z * φ (face (plane s) z))
    (MovingGraph.geometry (plane s)).surface at hi
  change 0 < ∫ z, (flow f s q).shock z * φ (face (plane s) z)
    ∂(MovingGraph.geometry (plane s)).surface
  rw [plane_surface] at hi ⊢
  exact integral_pos_of_integrable_nonneg_nonzero (x := y)
    ((shock_continuous f s q).mul (t.smooth.continuous.comp (face_cont (plane s)))) hi
    (fun z => mul_nonneg (positive f s q z).le (hn _)) (mul_pos (positive f s q y) hy).ne'

def profileIntegral (f : Profile) (s : ℝ) (ψ : Scalar) :=
  ∫ y, f.a (face (plane s) y) * ψ (face (plane s) y)

theorem work : (flow f s q).reversible φ = q.work * profileIntegral f s φ := by
  simp only [Flow.reversible, Geometry.body, compression_zero, zero_mul, integral_zero,
    Finset.sum_const_zero, zero_add, Geometry.sheet, profileIntegral, ← integral_const_mul]
  simp only [press, mul_assoc, show (flow f s q).geo.surface = volume from plane_surface s]
  rfl

theorem loss_integral :
    (flow f s q).geo.sheet φ (flow f s q).shock = q.loss * profileIntegral f s φ := by
  simp only [Geometry.sheet, shock, mul_assoc, show (flow f s q).geo.surface = volume
    from plane_surface s, profileIntegral, ← integral_const_mul]
  rfl

theorem balance (t : Test (flow f s q).geo.zone φ) :
    (flow f s q).growth φ + (flow f s q).outflow φ =
      (q.work + q.loss) * profileIntegral f s φ := by
  have h := five_heat (solution f s q) t (finite f s q t)
  rw [work, loss_integral] at h
  simp only [Geometry.body, Geometry.sheet, visc_zero, drag_zero, slip_zero, zero_mul,
    integral_zero, Finset.sum_const_zero, add_zero] at h
  linarith only [h]

end Kasumi.General.Shock
#print axioms Kasumi.General.Shock.compression_zero
#print axioms Kasumi.General.Shock.visc_zero
#print axioms Kasumi.General.Shock.drag_zero
#print axioms Kasumi.General.Shock.slip_zero
#print axioms Kasumi.General.Shock.plane_integrable
#print axioms Kasumi.General.Shock.shock_continuous
#print axioms Kasumi.General.Shock.finite
#print axioms Kasumi.General.Shock.detected
#print axioms Kasumi.General.Shock.work
#print axioms Kasumi.General.Shock.loss_integral
#print axioms Kasumi.General.Shock.balance
