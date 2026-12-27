import BandPivotLayer

/-! Both path operators are positive definite, even at a zero of d. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable (ha : 0<a) (hr : 0<r) (ht : 0≤t)

include ha ht in
theorem positive {g : ℝ} (hg : 0<g) {x : Tri} (h : x≠0) : 0<dot x (path a t g x) := by
  rw [energy]
  by_cases hx : x.1=0
  · by_cases hz : x.2.2=0
    · have hy : x.2.1≠0 := fun hy => h (by ext <;> simp [hx,hy,hz])
      rw [hx,hz,zero_sub,neg_sq]
      positivity
    positivity
  positivity

include ha ht in
theorem path_injective {g : ℝ} (hg : 0<g) : Function.Injective (path a t g) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hn
  have hp := positive ha ht hg hn
  simp [hx,dot] at hp

include ha hr ht in
theorem both_positive {x : Tri} (h : x≠0) :
    0<dot x (base a x) ∧ 0<dot x ((model a r t).S x) :=
  ⟨positive ha ha.le one_pos h,positive ha ht (by positivity : 0<2/(1+r)) h⟩

include ha in
theorem reference_injective : Function.Injective (base a) := path_injective ha ha.le one_pos

include ha hr ht in
theorem physical_injective : Function.Injective (model a r t).S :=
  path_injective ha ht (by positivity : 0<2/(1+r))

include ha hr ht in
theorem scale_positive : 0<r*ratio a r t := by
  rw [ratio]; positivity

include ha hr ht in
theorem scale_injective : Function.Injective (model a r t).C := by
  intro x y h
  change diag a r t x=diag a r t y at h
  simp only [diag,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext
    (mul_left_cancel₀ (scale_positive ha hr ht).ne' h.2.1) h.2.2)

include ha hr ht in
theorem constant_preimage : (model a r t).C (preimage a r t)=(model a r t).e := by
  change ((1:ℝ),r*ratio a r t*(1/(r*ratio a r t)),(1:ℝ))=ones
  rw [mul_div_cancel₀ _ (scale_positive ha hr ht).ne']
  rfl

theorem pin_preimage (a r t : ℝ) : first (preimage a r t)=1 := rfl

theorem pinned_at (a r t : ℝ) : (model a r t).pinnedAt first := ⟨rfl,fun _ => rfl⟩

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.positive
#print axioms Kasumi.BandPivot.Layer.path_injective
#print axioms Kasumi.BandPivot.Layer.both_positive
#print axioms Kasumi.BandPivot.Layer.reference_injective
#print axioms Kasumi.BandPivot.Layer.physical_injective
#print axioms Kasumi.BandPivot.Layer.scale_positive
#print axioms Kasumi.BandPivot.Layer.scale_injective
#print axioms Kasumi.BandPivot.Layer.constant_preimage
#print axioms Kasumi.BandPivot.Layer.pin_preimage
#print axioms Kasumi.BandPivot.Layer.pinned_at
