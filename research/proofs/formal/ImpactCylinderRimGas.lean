import ImpactCylinderRimRows
import ImpactResolvedWitness

/-! Every signed five-vector occurs as the normal flux jump of two
positive constant states of the same ideal gas (γ = 2, cᵥ = 1). -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

structure Gas where
  ρ : ℝ
  p : ℝ
  v : Vec
  density : 0 < ρ
  pressure : 0 < p
  flow : 0 < v 0

def gasFlux (g : Gas) : Rows :=
  (2*g.p*g.v 0 + (g.ρ*g.v 0)*dot g.v g.v/2,
    fun i => g.p * Resolved.axis i + (g.ρ*g.v 0)*g.v i,g.ρ*g.v 0)

def Stencil (L : ℝ) (x : Rows) :=
  0 < L ∧ 3*L ≤ x.1 ∧ x.1 ≤ 5*L ∧ 9*L ≤ x.2.1 0 ∧
  |x.2.1 1| ≤ L ∧ |x.2.1 2| ≤ L ∧ L ≤ x.2.2 ∧ x.2.2 ≤ 3*L

theorem axial_root {L E j : ℝ} {P : Vec} (h : Stencil L (E,P,j)) :
    ∃ u : ℝ, 0 < u ∧ 0 < P 0 - j*u ∧
      (2*P 0*u - 3/2*j*u^2)*j + ((P 1)^2+(P 2)^2)/2 = E*j := by
  obtain ⟨hL,hE,hE',hP,hy,hz,hj,hj'⟩ := h
  change 3*L ≤ E at hE
  change E ≤ 5*L at hE'
  change 9*L ≤ P 0 at hP
  change |P 1| ≤ L at hy
  change |P 2| ≤ L at hz
  change L ≤ j at hj
  change j ≤ 3*L at hj'
  let f := fun u : ℝ => (2*P 0*u - 3/2*j*u^2)*j + ((P 1)^2+(P 2)^2)/2
  have hj₀ := hL.trans_le hj
  have h₀ : f 0 < E*j := by
    simp only [f,mul_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,zero_mul,zero_add]
    nlinarith [sq_le_sq.mpr (hy.trans (le_abs_self _)),sq_le_sq.mpr (hz.trans (le_abs_self _)),
      mul_le_mul hE hj hL.le (hL.trans_le hj |>.le.trans (by linarith : j ≤ E)),sq_pos_of_pos hL]
  have h₁ : E*j ≤ f 1 := by
    have hc : E ≤ 2*P 0 - 3/2*j := by linarith
    simp only [f,one_pow,mul_one]
    nlinarith [mul_le_mul_of_nonneg_right hc hj₀.le,sq_nonneg (P 1),sq_nonneg (P 2)]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn f (Icc 0 1) by unfold f; fun_prop) (show E*j ∈ Icc (f 0) (f 1) from ⟨h₀.le,h₁⟩)
  refine ⟨u,lt_of_le_of_ne hu.1 ?_,?_,he⟩
  · exact fun hzero => h₀.ne (hzero.symm ▸ he)
  nlinarith [mul_le_mul_of_nonneg_left hu.2 hj₀.le]

theorem from_flux {L : ℝ} {x : Rows} (hx : Stencil L x) :
    ∃ g : Gas, gasFlux g = x := by
  rcases x with ⟨E,P,j⟩
  have hj : 0 < j := hx.1.trans_le hx.2.2.2.2.2.2.1
  obtain ⟨u,hu,hp,he⟩ := axial_root hx
  refine ⟨⟨j/u,P 0-j*u,![u,P 1/j,P 2/j],div_pos hj hu,hp,hu⟩,?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [gasFlux,dot,Fin.sum_univ_three]
    field_simp
    linear_combination 2 * j * he
  · funext i
    fin_cases i <;> simp [gasFlux,Resolved.axis,Resolved.axialVector] <;> field_simp
  simp [gasFlux,div_mul_cancel₀ _ hu.ne']

def background (L : ℝ) : Rows := (4*L,![10*L,0,0],2*L)

theorem every_jump (x : Rows) : ∃ l r : Gas, gasFlux r - gasFlux l = x := by
  let L := 1 + |x.1| + |x.2.1 0| + |x.2.1 1| + |x.2.1 2| + |x.2.2|
  have hL : 0 < L := by unfold L; positivity
  have h : Stencil L (background L) := by
    simp [Stencil,background,hL]
    all_goals repeat' constructor
    all_goals linarith
  have k : Stencil L (background L + x) := by
    simp [Stencil,background,hL]
    all_goals repeat' constructor
    all_goals unfold L
    all_goals linarith [le_abs_self x.1,neg_le_abs x.1,le_abs_self (x.2.1 0),
      abs_nonneg (x.2.1 1),abs_nonneg (x.2.1 2),neg_le_abs (x.2.1 0),
      le_abs_self x.2.2,neg_le_abs x.2.2]
  obtain ⟨l,hl⟩ := from_flux h
  obtain ⟨r,hr⟩ := from_flux k
  exact ⟨l,r,by rw [hr,hl,add_sub_cancel_left]⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.axial_root
#print axioms Kasumi.Impact.Atlas.Cylinder.from_flux
#print axioms Kasumi.Impact.Atlas.Cylinder.every_jump
