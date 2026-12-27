import PressureWorkIntegral

/-! An exact common divisor of the position and denominator suffices. The residual need not be included in that gcd. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {M L a b : ℝ} (hM : 0 < M) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
  (p : Vec V)

variable (e : Encoded V) (hd : 0 < e.den) (hr : 0 < productRD e)
  (hc : 0 < curvature g e M)

open ExactCG

def dividesScalar (a x : ℝ) := ∃ c : ℤ, x=a*c
def dividesAll (a : ℝ) (w : Vec V) := ∀ i, dividesScalar a (w i)
def headShares (M a : ℝ) :=
  dividesScalar a (curvature g e M*e.den) ∧
    dividesAll a (curvature g e M • e.x+productRD e • e.d)
def tailNum (M a : ℝ) :=
  (nextDen g e M a*productRD e) • nextR g e M a+
    (e.den*dot V (nextR g e M a) (nextR g e M a)) • e.d

omit [Fintype V] [Fintype E] in
theorem by_one {r : ℝ} (hr : Whole r) : dividesScalar 1 r := by
  obtain ⟨c,hc⟩ := hr
  exact ⟨c,by rw [one_mul,hc]⟩

omit [Fintype V] [Fintype E] in
theorem vector_by_one {x : Vec V} (hx : IntegralVec x) : dividesAll 1 x :=
  fun i => by_one (hx i)

include ha
omit [Fintype V] [Fintype E] in
theorem integer_quotient {r : ℝ} (h : dividesScalar a r) : Whole (r/a) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,by rw [hc,mul_div_cancel_left₀ _ ha.ne']⟩

omit [Fintype V] [Fintype E] in
theorem vector_quotient {x : Vec V} (h : dividesAll a x) : IntegralVec (a⁻¹ • x) := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div]
  exact integer_quotient ha (h i)

include hb in
theorem divided_code (u : Vec E) (hw : Cleared g M)
    (h0 : IntegralVec (L • residual g u p)) (h : IntegerCode e)
    (hx : e.r=rescaled g u p e M L)
    (h₁ : headShares g e M a)
    (h₂ : IntegralVec (tailNum g e M a) → dividesAll b (tailNum g e M a)) :
    IntegerCode (shifted g e M a b) := by
  have hd : Whole (nextDen g e M a) := integer_quotient ha h₁.1
  have hp : IntegralVec (nextX g e M a) := vector_quotient ha h₁.2
  have hr : IntegralVec (nextR g e M a) := by
    rw [rebuild_residual g u p e M L a b hx]
    exact lattice_sub (lattice_smul hd h0) (action_integral g hw hp)
  exact ⟨hp,hr,vector_quotient hb (h₂ (direction_integral g e h hr hd)),hd⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.by_one
#print axioms Kasumi.PressureWork.vector_by_one
#print axioms Kasumi.PressureWork.integer_quotient
#print axioms Kasumi.PressureWork.vector_quotient
#print axioms Kasumi.PressureWork.divided_code
