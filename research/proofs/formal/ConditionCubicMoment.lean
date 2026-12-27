import ConditionCubic

/-! On one fixed prefix each centered sixth moment is exactly a convex quadratic in the product deviation. Its vertex is programmable by a rational pressure origin. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

def vertex (r : ℚ) := 15*r+10*r^3
def offset (r : ℚ) := 54+270*r^2+90*r^4+3*r^6-3*(vertex r)^2

theorem three_powers (h : x+y+z=0) (h₂ : x^2+y^2+z^2=6) :
    x^3+y^3+z^3=3*(x*y*z) ∧ x^4+y^4+z^4=18 ∧ x^5+y^5+z^5=15*(x*y*z) ∧
      x^6+y^6+z^6=54+3*(x*y*z)^2 := by
  have ht : z = -x-y := by linarith only [h]
  refine ⟨by rw [ht];ring,?_,?_,?_⟩
  · calc
      _ = (x^2+y^2+z^2)^2/2 := by rw [ht];ring
      _ = 18 := by rw [h₂];norm_num
  · calc
      _ = 5/2*(x^2+y^2+z^2)*(x*y*z) := by rw [ht];ring
      _ = _ := by rw [h₂];ring
  rw [cubic_identity h,h₂]
  norm_num

theorem shifted_sixth (r : ℚ) (h : x+y+z=0) (h₂ : x^2+y^2+z^2=6) :
    (x-r)^6+(y-r)^6+(z-r)^6=(offset r:ℝ)+3*(x*y*z-vertex r)^2 := by
  obtain ⟨h₃,h₄,h₅,h₆⟩ := three_powers h h₂
  calc
    _ = (x^6+y^6+z^6)-6*r*(x^5+y^5+z^5)+15*(r:ℝ)^2*(x^4+y^4+z^4)-
      20*(r:ℝ)^3*(x^3+y^3+z^3)+15*(r:ℝ)^4*(x^2+y^2+z^2)-
      6*(r:ℝ)^5*(x+y+z)+3*(r:ℝ)^6 := by ring
    _ = _ := by
      rw [h,h₂,h₃,h₄,h₅,h₆,offset,vertex]
      push_cast
      ring

theorem cubic_readout (h : Fixed D g y₀ α A) :
    testSum A.points (fun p => (p-5)^3)=3*deviation A := by
  obtain ⟨x,y,z,hp,h₁,h₂,hc⟩ := centered_cubic D g y₀ α h
  simpa [testSum,hp,hc,←add_assoc] using (three_powers h₁ h₂).1

theorem sixth_readout (h : Fixed D g y₀ α A) (r : ℚ) :
    testSum A.points (fun p => (p-↑(5+r))^6)=(offset r:ℝ)+3*(deviation A-vertex r)^2 := by
  obtain ⟨x,y,z,hp,h₁,h₂,hc⟩ := centered_cubic D g y₀ α h
  simp [testSum,hp,hc,←add_assoc]
  exact shifted_sixth r h₁ h₂

end Kasumi.Condition
#print axioms Kasumi.Condition.three_powers
#print axioms Kasumi.Condition.shifted_sixth
#print axioms Kasumi.Condition.cubic_readout
#print axioms Kasumi.Condition.sixth_readout
