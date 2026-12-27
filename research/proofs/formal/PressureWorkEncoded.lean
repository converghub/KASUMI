import PressureWorkSolver

/-! Projective CG with independently rescaled integer state and direction. Positive common divisors may be chosen at each step. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {M L a b : ℝ} (hM : 0 < M) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
  (p : Vec V)

structure Encoded (V : Type*) where
  x : Vec V
  r : Vec V
  d : Vec V
  den : ℝ

variable (e : Encoded V)

def normR := dot V e.r e.r
def productRD := dot V e.r e.d
def curvature (M : ℝ) := M*energy g e.d
def factorD (L : ℝ) := normR e/(L*e.den*productRD e)
def decode (M L : ℝ) : ExactCG.State (Vec V) :=
  ⟨p+(M/(L*e.den)) • e.x, (1/(L*e.den)) • e.r, factorD e L • e.d⟩

def nextDen (M a : ℝ) := curvature g e M*e.den/a
def nextX (M a : ℝ) := a⁻¹ • (curvature g e M • e.x+productRD e • e.d)
def nextR (M a : ℝ) :=
  a⁻¹ • (curvature g e M • e.r-productRD e • (M • A g e.d))
def nextD (M a b : ℝ) :=
  let z := nextR g e M a
  b⁻¹ • ((nextDen g e M a*productRD e) • z+(e.den*dot V z z) • e.d)
def shifted (M a b : ℝ) : Encoded V :=
  ⟨nextX g e M a,nextR g e M a,nextD g e M a b,nextDen g e M a⟩

def stepCode (M a b : ℝ) := if e.r=0 then e else shifted g e M a b
def fitCode := 0 < e.den ∧ (e.r ≠ 0 → 0 < productRD e)

variable (hd : 0 < e.den) (hr : 0 < productRD e) (hc : 0 < curvature g e M)

include hd hc ha in
theorem denom_pos : 0 < nextDen g e M a := div_pos (mul_pos hc hd) ha

theorem resid_orth : dot V (nextR g e M a) e.d=0 := by
  rw [nextR,map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,
    map_smul,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,dot_comm (A g e.d),curvature,energy,productRD]
  simp only [smul_eq_mul]
  ring

theorem next_link :
    productRD (shifted g e M a b) =
      b⁻¹*(nextDen g e M a*productRD e*normR (shifted g e M a b)) := by
  simp only [productRD,normR,shifted,nextD,map_smul,map_add,resid_orth,smul_eq_mul,
    mul_zero,add_zero]

include hb hd hr hc ha in
theorem advanced_fit : fitCode (shifted g e M a b) := by
  have he := denom_pos g ha e hd hc
  refine ⟨he,fun hn => ?_⟩
  rw [next_link]
  exact mul_pos (inv_pos.mpr hb) (mul_pos (mul_pos he hr) (dot_pos _ hn))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.denom_pos
#print axioms Kasumi.PressureWork.resid_orth
#print axioms Kasumi.PressureWork.next_link
#print axioms Kasumi.PressureWork.advanced_fit
