import BandPivotLayerRegular
import BandPivotDensity

/-! The two benchmark poles; two second crossings on the same material
rays; and a tangency where a sign-change search misses the failure. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}

theorem unit_slice (ht : 0≤t) :
    denom (3/4) 1 t=(12-t)*(16*t+15)/(20*(t+6)) := by
  rw [denom,ratio]
  field_simp
  ring

theorem dense_slice (ht : 0≤t) :
    denom (3/2) 16 t=(9-t)*(32*t+6)/(3*(16*t+6)) := by
  rw [denom,ratio]
  field_simp
  ring

theorem unit_data :
    let P := model (3/4) 1 12
    P.mass=27/2 ∧ P.alpha=6 ∧ P.h=(0,3,0) ∧ P.d=0 ∧ P.shift (1/2)=9/8 := by
  dsimp only
  norm_num [Scheme.shift,least,mass_eq,alpha_eq,h_eq,d_eq,denom,ratio]

theorem dense_data :
    let P := model (3/2) 16 9
    P.mass=12 ∧ P.alpha=51/5 ∧ P.h=(0,5/3,0) ∧ P.d=0 ∧ P.shift (1/2)=10/17 := by
  dsimp only
  norm_num [Scheme.shift,least,mass_eq,alpha_eq,h_eq,d_eq,denom,ratio]

theorem unit_ray (ha : 0<a) :
    denom a 1 (16*a)=0 ↔ a=3/4 ∨ a=9 := by
  rw [crossing ha (by norm_num) (by norm_num)]
  have h : quadratic 1 16 a=(a-3/4)*(a-9) := by rw [quadratic,centerCoeff,lambda]; ring
  rw [h,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem dense_ray (ha : 0<a) :
    denom a 16 (6*a)=0 ↔ a=1/3 ∨ a=3/2 := by
  rw [crossing ha (by norm_num) (by norm_num)]
  have h : quadratic 16 6 a=(a-1/3)*(a-3/2) := by rw [quadratic,centerCoeff,lambda]; ring
  rw [h,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem tangent_example (ha : 0<a) :
    0≤denom a (10/13) (13*a) ∧ (denom a (10/13) (13*a)=0 ↔ a=3) := by
  have h : quadratic (10/13) 13 a=(a-3)^2 := by rw [quadratic,centerCoeff,lambda]; ring
  rw [crossing ha (by norm_num) (by norm_num),ray ha (by norm_num) (by norm_num),
    h,sq_eq_zero_iff,sub_eq_zero]
  exact ⟨mul_nonneg (prefactor_pos ha (by norm_num) (by norm_num)).le (sq_nonneg _),Iff.rfl⟩

theorem genuine_obstruction {a r : ℝ} (ha : 0<a) (hr : 0<r) :
    let P := model a r (pole a r)
    Function.Bijective P.S ∧ (∀ x, x≠0 → 0<dot x (P.S x)) ∧
      P.m testLoad=0 ∧ ¬∃ c : ℝ, P.equilibrium testLoad c
        (state P.H columns testLoad 0-c•P.aux 0) := by
  have hp := pole_pos ha hr
  have hi := physical_injective ha hr hp.le
  exact ⟨⟨hi,LinearMap.surjective_of_injective hi⟩,fun _ hx => (both_positive ha hr hp.le hx).2,
    failed ha hr hp ((signs ha hr hp.le).2.1.mpr rfl)⟩

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.unit_slice
#print axioms Kasumi.BandPivot.Layer.dense_slice
#print axioms Kasumi.BandPivot.Layer.unit_data
#print axioms Kasumi.BandPivot.Layer.dense_data
#print axioms Kasumi.BandPivot.Layer.unit_ray
#print axioms Kasumi.BandPivot.Layer.dense_ray
#print axioms Kasumi.BandPivot.Layer.tangent_example
#print axioms Kasumi.BandPivot.Layer.genuine_obstruction
