import medium_ann_inverse

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

/-! A shared measurement error at the middle tap occurs with opposite
signs in the two differences. These are differences after subtraction
of the known inertial contributions. -/

def LiquidData (H q m u ε α μ x y : ℝ) : Prop :=
  0 < α ∧ 0 < μ ∧ ∃ e₀ e₁ e₂ : ℝ, |e₀| ≤ ε ∧ |e₁| ≤ ε ∧ |e₂| ≤ ε ∧
    x = α*darcyWeight H q m + μ*viscWeight H q m + (e₁-e₀) ∧
    y = α*darcyWeight H m u + μ*viscWeight H m u + (e₂-e₁)

variable {H q m u ε : ℝ}

/-- Two positive coefficient pairs with the same data and opposite heat shifts. -/
theorem liquid_pair (hH : 0 < H) (hq : 0 < q) (hm : q < m) (hu : m < u) (he : 0 < ε) :
    ∃ α μ α' μ' x y : ℝ, LiquidData H q m u ε α μ x y ∧ LiquidData H q m u ε α' μ' x y ∧
      H*darcyWeight H q u*α' - H*darcyWeight H q u*α = 2*liquidCap H q m u ε ∧
      H*viscWeight H q u*μ - H*viscWeight H q u*μ' = 2*liquidCap H q m u ε := by
  obtain ⟨hA,hB,_⟩ := tap_band hH hq (hm.trans hu)
  have hD := tap_det_pos hH hq hm hu
  let a := 4*ε*viscWeight H q u / tapDet H q m u
  let b := 4*ε*darcyWeight H q u / tapDet H q m u
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have h₁ : a*darcyWeight H q m - b*viscWeight H q m = -4*ε := by
    unfold a b
    field_simp
    rw [← visc_weight_add H q m u,← darcy_weight_add H q m u]
    unfold tapDet
    ring
  have h₂ : a*darcyWeight H m u - b*viscWeight H m u = 4*ε := by
    unfold a b
    field_simp
    rw [← visc_weight_add H q m u,← darcy_weight_add H q m u]
    unfold tapDet
    ring
  have ep := (abs_of_pos he).le
  have en : |-ε| ≤ ε := by rw [abs_neg]; exact ep
  refine ⟨1,1+b,1+a,1,_,_,⟨one_pos,by positivity,ε,-ε,ε,ep,en,ep,rfl,rfl⟩,
    ⟨by positivity,one_pos,-ε,ε,-ε,en,ep,en,?_,?_⟩,?_,?_⟩
  · linarith only [h₁]
  · linarith only [h₂]
  · unfold a liquidCap
    ring
  · unfold b liquidCap
    ring

theorem two_point_error {a b c : ℝ} (h : b - a = 2*c) (v : ℝ) :
    c ≤ |v-a| ∨ c ≤ |v-b| := by
  rcases le_total (a+b) (2*v) with h'|h'
  · exact Or.inl ((show c ≤ v-a by linarith).trans (le_abs_self _))
  · exact Or.inr ((show c ≤ -(v-b) by linarith).trans (neg_le_abs _))

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.liquid_pair
#print axioms Kasumi.FreeBoundary.Medium.Annulus.two_point_error
