import BandPivotInfimum
import BandPivotLayerRegular
import BandPivotDensity

/-! The phase diagram and the shift threshold use positive reference
Mach M with end modulus one and central modulus 1/k. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable {k M : ℝ} (ha : 0<a) (hr : 0<r) (hk : 0<k)

def sample (r k M : ℝ) := model (M^2) r (k*M^2)

theorem model_denominator (r k M : ℝ) : (sample r k M).d=acoustic r k M :=
  d_eq _ _ _

include hr hk in
theorem no_shift {γ : ℝ} (hm : 0<M) :
    (sample r k M).shift γ=0 ↔ γ*(2*M^2+k*M^2) ≤ acoustic r k M := by
  have ha' : 0<M^2 := by positivity
  have ht' : 0≤k*M^2 := by positivity
  rw [pivot_legacy _ (show 0<(sample r k M).alpha from scaled_total_pos ha' hr ht'),
    model_denominator,sample,mass_eq]

include hk in
theorem uniform_no_shift {γ : ℝ} (hγ : 0≤γ) (hg : γ≤1) :
    (∀ r M : ℝ, 0<r → 0<M → (sample r k M).shift γ=0) ↔ k≤(4-2*γ)/(1+γ) := by
  rw [←sharp_material hk hγ hg,uniform_floor hk,←sharp_mach hk]
  exact ⟨fun h r M h₁ h₂ => (no_shift h₁ hk h₂).mp (h r M h₁ h₂),
    fun h r M h₁ h₂ => (no_shift h₁ hk h₂).mpr (h r M h₁ h₂)⟩

include hk in
theorem half_switch :
    (∀ r M : ℝ, 0<r → 0<M → (sample r k M).shift (1/2)=0) ↔ k≤2 := by
  rw [uniform_no_shift hk (by norm_num) (by norm_num)]
  norm_num

include hr hk in
theorem acoustic_positive (hm : 0<M) (h : k≤4) : 0<(sample r k M).d :=
  (model_denominator _ _ _).symm ▸ uniform_ray (by positivity : 0<M^2) hr hk h

include hr in
theorem acoustic_crossings (hk₄ : 4<k) (hc : critical k<r) (hm : 0<M) :
    (sample r k M).d=0 ↔ M=Real.sqrt (lower r k) ∨ M=Real.sqrt (upper r k) := by
  have hk' : 0<k := by linarith
  have ht' := (phase_diagram hr hk₄).2.2.mpr hc
  obtain ⟨hp,hq⟩ := ordered hr hk' ht'
  have he (x : ℝ) (hx : 0<x) : M^2=x ↔ M=Real.sqrt x := by
    rw [←Real.sqrt_inj (sq_nonneg M) hx.le,Real.sqrt_sq hm.le]
  rw [model_denominator,acoustic,two_roots (by positivity) hr hk' ht',
    he _ hp,he _ (hp.trans hq)]

include hr hk in
theorem restored_at_every_scale {γ : ℝ} (hm : 0<M) (hg : 0<γ) (b : Tri) :
    let P := sample r k M
    ∃ y, P.S (P.pressure columns (P.shift γ) b y)=b :=
  solve_shifted (by positivity : 0<M^2) hr (by positivity : 0≤k*M^2) hg b

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.model_denominator
#print axioms Kasumi.BandPivot.Layer.no_shift
#print axioms Kasumi.BandPivot.Layer.uniform_no_shift
#print axioms Kasumi.BandPivot.Layer.half_switch
#print axioms Kasumi.BandPivot.Layer.acoustic_positive
#print axioms Kasumi.BandPivot.Layer.acoustic_crossings
#print axioms Kasumi.BandPivot.Layer.restored_at_every_scale
