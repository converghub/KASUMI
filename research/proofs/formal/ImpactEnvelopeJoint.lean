import ImpactEnvelopeMinimax
import ImpactError

/-! Joint uncertainty of reversible work, front heating and three correlated signed errors. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {A : ι → Reading} {l r : ι} {L H : ℝ}
variable {Eligible : (Plane → ℝ) → Prop}


open Film

theorem signed_spread (D r s α β γ center estimate radius : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∀ x y z, CoupledErrors D r s x y z →
      |center+α*x+β*y+γ*z-estimate| ≤ radius) ↔
    |center+α*D-estimate| + Film.margin r s α β γ ≤ radius := by
  constructor
  · intro h
    obtain ⟨u,hu,hu'⟩ := extremizer (α-β) r hr
    obtain ⟨v,hv,hv'⟩ := extremizer (β-γ) s hs
    have h1 := h (D+u) (v-u) (-v) (error_coordinates.mpr ⟨u,v,hu,hv,rfl,rfl,rfl⟩)
    have h2 := h (D+-u) (-v- -u) (- -v) (error_coordinates.mpr
      ⟨-u,-v,by simpa using hu,by simpa using hv,rfl,rfl,rfl⟩)
    rw [abs_le] at h1 h2
    rw [Film.margin,←hu',←hv']
    rcases abs_cases (center+α*D-estimate) with he | he <;> rw [he.1] <;> linarith
  intro h x y z he
  rw [show center+α*x+β*y+γ*z-estimate =
    (center+α*D-estimate)+(α*x+β*y+γ*z-α*D) by ring]
  exact (abs_add_le _ _).trans
    ((add_le_add le_rfl (weighted_error he α β γ)).trans h)

theorem joint_risk (h : Range A l r Eligible L H)
    (D R S a b α β γ base estimate radius : ℝ) (hr : 0 ≤ R) (hs : 0 ≤ S) :
    (∀ F, Eligible F → Reads A F →
      ∀ x y z, CoupledErrors D R S x y z →
      |base + a*stored A l r F + b*dissipation A l r F + α*x+β*y+γ*z-estimate| ≤ radius) ↔
    |base + a*((L+H)/2-(A l).U)+b*((A r).U-(L+H)/2)+α*D-estimate| +
      |a-b| * ((H-L)/2) + Film.margin R S α β γ ≤ radius := by
  simp only [signed_spread D R S α β γ _ estimate radius hr hs]
  have hh := work_heat h a b (estimate-base-α*D) (radius-Film.margin R S α β γ)
  have he (u v : ℝ) : base + u + v + α*D-estimate = u+v-(estimate-base-α*D) := by ring
  simp only [he,← le_sub_iff_add_le]
  simpa only [← le_sub_iff_add_le] using hh

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.signed_spread
#print axioms Kasumi.Impact.Envelope.joint_risk
