import ImpactGermElliptic

/-! A second criterion for changing the caloric law. It only tests
three coefficients of the genuine local Hessian. It does not require
agreement with the reference caloric germ or its equation of state. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

abbrev Pair := ℝ × ℝ

def chart (u : Interface.Caloric) (p : Pair) := u.U p.1 p.2

def ray (p z : Pair) (t : ℝ) := p + t • z

theorem ray_slope (p z : Pair) (t : ℝ) : HasDerivAt (ray p z) z t := by
  simpa only [ray,one_smul] using (((hasDerivAt_id' t).smul_const z).const_add p)

theorem chart_regular {u : Interface.Caloric} {p : Pair}
    (h : Interface.Germ.Smooth u) (hp : 0 < p.1) : ContDiffAt ℝ 2 (chart u) p := by
  have ho : IsOpen {x : Pair | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  exact (h.contDiffAt (ho.mem_nhds hp)).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

def hessian (u : Interface.Caloric) (p : Pair) :=
  fderiv ℝ (fderiv ℝ (chart u)) p

theorem chart_second {u : Interface.Caloric} {p : Pair} (h : ContDiffAt ℝ 2 (chart u) p) (z : Pair) :
    (∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (chart u ∘ ray p z) t) ∧
    HasDerivAt (deriv (chart u ∘ ray p z)) (hessian u p z z) 0 := by
  have hz : ray p z 0 = p := by simp [ray]
  have ht : Tendsto (ray p z) (𝓝 0) (𝓝 p) := by
    simpa only [hz] using (ray_slope p z 0).continuousAt.tendsto
  have he : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (chart u ∘ ray p z)
      (fderiv ℝ (chart u) (ray p z t) z) t := by
    filter_upwards [ht.eventually (h.eventually (by simp))] with t h₀
    exact (h₀.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (ray_slope p z t)
  refine ⟨he.mono fun _ ht => ht.differentiableAt,?_⟩
  have hd : DifferentiableAt ℝ (fderiv ℝ (chart u)) (ray p z 0) := by
    rw [hz]
    exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hs := (hd.hasFDerivAt.comp_hasDerivAt 0 (ray_slope p z 0)).clm_apply
    (hasDerivAt_const (0:ℝ) z)
  simp only [Function.comp_apply,map_zero,add_zero,hz] at hs
  exact hs.congr_of_eventuallyEq (he.mono fun _ h₀ => h₀.deriv)

structure Curvature where
  a : ℝ
  b : ℝ
  c : ℝ

def quadratic (H : Curvature) (v s : ℝ) := H.a*v^2 + 2*H.b*v*s + H.c*s^2

def coefficients (u : Interface.Caloric) (p : Pair) (κ : ℝ) : Curvature :=
  let B := hessian u p
  let V := (κ,0)
  let E := (0,1)
  ⟨B V V,(B V E + B E V)/2,B E E⟩

theorem quadratic_chart (u : Interface.Caloric) (p : Pair) (κ v s : ℝ) :
    hessian u p (κ*v,s) (κ*v,s) = quadratic (coefficients u p κ) v s := by
  have he : (κ*v,s) = v • ((κ,0) : Pair) + s • ((0,1) : Pair) := by
    ext <;> simp [mul_comm]
  rw [he]
  simp only [quadratic,coefficients,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

def determinant (H : Curvature) := H.a*H.c-H.b^2
def trace (H : Curvature) := H.a+H.c
def floorValue (H : Curvature) := determinant H / trace H

theorem floor_pos {H : Curvature} (he : 0 < determinant H) (ht : 0 < trace H) :
    0 < floorValue H := div_pos he ht

theorem floor_bound {H : Curvature} (ht : 0 < trace H) (v s : ℝ) :
    floorValue H * (v^2+s^2) ≤ quadratic H v s := by
  rw [floorValue,div_mul_eq_mul_div,div_le_iff₀ ht]
  unfold quadratic trace determinant
  linarith only [sq_nonneg (H.a*v+H.b*s),sq_nonneg (H.b*v+H.c*s)]

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.ray_slope
#print axioms Kasumi.Impact.Atlas.Reinforced.chart_regular
#print axioms Kasumi.Impact.Atlas.Reinforced.chart_second
#print axioms Kasumi.Impact.Atlas.Reinforced.quadratic_chart
#print axioms Kasumi.Impact.Atlas.Reinforced.floor_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.floor_bound
