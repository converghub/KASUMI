import ImpactAtlasAllocation

/-! Prices for a continuum closure gap, distance to the continuous-time discretization, and distance to the fully converged implicit update. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

open Film

def admissible (D B r s x y z : ℝ) :=
  ∃ g, |g| ≤ B ∧ CoupledErrors (D-g) r s x y z

def price (B r s α β γ : ℝ) := |α| * B + margin r s α β γ

theorem protected_error {D B r s x y z : ℝ} (h : admissible D B r s x y z)
    (α β γ : ℝ) :
    |α*x+β*y+γ*z-α*D| ≤ price B r s α β γ := by
  obtain ⟨g,hg,he⟩ := h
  rw [show α*x+β*y+γ*z-α*D = -(α*g)+(α*x+β*y+γ*z-α*(D-g)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hg (abs_nonneg _)) (weighted_error he α β γ)

theorem price_exists {B r s : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (D α β γ : ℝ) :
    ∃ x y z, admissible D B r s x y z ∧
      α*x+β*y+γ*z = α*D + price B r s α β γ := by
  obtain ⟨g,hg,eg⟩ := extremizer α _ hb
  obtain ⟨u,hu,eu⟩ := extremizer (α-β) _ hr
  obtain ⟨v,hv,ev⟩ := extremizer (β-γ) _ hs
  refine ⟨D- -g+u,v-u,-v,⟨-g,by rwa [abs_neg],
    error_coordinates.mpr ⟨u,v,hu,hv,rfl,rfl,rfl⟩⟩,?_⟩
  rw [price,margin,←eg,←eu,←ev]
  ring

theorem price_iff {B r s : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (D α β γ estimate radius : ℝ) :
    (∀ x y z, admissible D B r s x y z → |α*x+β*y+γ*z-estimate| ≤ radius) ↔
      |estimate-α*D| + price B r s α β γ ≤ radius := by
  constructor
  · intro h
    obtain ⟨x,y,z,hp,ep⟩ := price_exists hb hr hs D α β γ
    obtain ⟨u,v,w,hn,en⟩ := price_exists hb hr hs D (-α) (-β) (-γ)
    have pp : price B r s (-α) (-β) (-γ) = price B r s α β γ := by
      simp only [price,margin,show -α - -β = -(α-β) by ring,show -β - -γ = -(β-γ) by ring,abs_neg]
    rw [pp] at en
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [ep,en,(abs_le.mp (h _ _ _ hp)).2,(abs_le.mp (h _ _ _ hn)).1]
  intro h x y z hp
  rw [show α*x+β*y+γ*z-estimate = -(estimate-α*D)+(α*x+β*y+γ*z-α*D) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  exact (add_le_add le_rfl (protected_error hp α β γ)).trans h

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.protected_error
#print axioms Kasumi.Impact.Atlas.Control.price_exists
#print axioms Kasumi.Impact.Atlas.Control.price_iff
