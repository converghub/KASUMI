import BandPivotFloor

/-! Exact threshold for avoiding the shift on an entire family.
The quantifiers include arbitrarily small positive acoustic storage. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable {k M : ℝ} (ha : 0<a) (hr : 0<r) (hk : 0<k)
variable {γ : ℝ}

include hk in
theorem approach_one {ε : ℝ} (hε : 0<ε) :
    ∃ r a : ℝ, 0<r ∧ 0<a ∧ relative r k a < 1+ε := by
  have hr' : 0<ε/k := by positivity
  refine ⟨_,_,hr',one_pos,?_⟩
  rw [relative_exact one_pos hr' hk,div_mul_cancel₀ _ hk.ne']
  have h₁ : (1-k)/(k+2)<1 := by
    rw [div_lt_iff₀ (by positivity : 0<k+2)]; linarith
  have h₂ : ε*1*(6+1)/((3+1)*(6+ε*1))<ε := by
    rw [div_lt_iff₀ (by positivity : 0<(3+1)*(6+ε*1))]
    nlinarith
  have hx := lt_trans (mul_lt_of_lt_one_left (by positivity) h₁) h₂
  rw [←neg_sub 1 k,neg_div,neg_mul,sub_neg_eq_add]
  linarith only [hx]

include hk in
theorem uniform_floor :
    (∀ r a : ℝ, 0<r → 0<a → γ≤relative r k a) ↔ γ≤min 1 (floorRatio k) := by
  rw [le_min_iff]
  constructor
  · intro h
    constructor
    · by_contra! hn
      obtain ⟨r,a,hr',ha',hx⟩ := approach_one hk (sub_pos.mpr hn)
      linarith only [hx,h r a hr' ha']
    by_contra! hn
    obtain ⟨r,a,hr',ha',hx⟩ := approach_floor hk (sub_pos.mpr hn)
    linarith only [hx,h r a hr' ha']
  rintro ⟨h₁,h₂⟩ r a hr' ha'
  rcases le_or_gt k 1 with h|h
  · exact h₁.trans (flat_side ha' hr' hk h)
  exact h₂.trans (sharp_side ha' hr' h).le

include hk in
theorem sharp_material (hγ : 0≤γ) (hg : γ≤1) :
    (∀ r a : ℝ, 0<r → 0<a → γ≤relative r k a) ↔ k≤(4-2*γ)/(1+γ) := by
  rw [uniform_floor hk,le_min_iff,and_iff_right hg,floorRatio,
    le_div_iff₀ (by positivity : 0<k+2),le_div_iff₀ (by positivity : 0<1+γ)]
  constructor <;> intro h <;> linarith only [h]

include hk in
theorem sharp_mach :
    (∀ r M : ℝ, 0<r → 0<M → γ*(2*M^2+k*M^2)≤acoustic r k M) ↔
      γ≤min 1 (floorRatio k) := by
  rw [←uniform_floor hk]
  constructor
  · intro h r a hr' ha'
    have hx := h r (Real.sqrt a) hr' (Real.sqrt_pos_of_pos ha')
    rw [acoustic,Real.sq_sqrt ha'.le] at hx
    exact (le_div_iff₀ (by positivity)).mpr hx
  intro h r M hr' hm
  have hx := h r (M^2) hr' (by positivity)
  exact (le_div_iff₀ (by positivity : 0<2*M^2+k*M^2)).mp hx

include hk in
theorem sharp_half :
    (∀ r M : ℝ, 0<r → 0<M → (1/2)*(2*M^2+k*M^2)≤acoustic r k M) ↔ k≤2 := by
  rw [sharp_mach hk,le_min_iff,floorRatio,le_div_iff₀ (by positivity : 0<k+2)]
  constructor <;> intro h
  · linarith only [h.2]
  exact ⟨by norm_num,by linarith only [h]⟩

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.approach_one
#print axioms Kasumi.BandPivot.Layer.uniform_floor
#print axioms Kasumi.BandPivot.Layer.sharp_material
#print axioms Kasumi.BandPivot.Layer.sharp_mach
#print axioms Kasumi.BandPivot.Layer.sharp_half
