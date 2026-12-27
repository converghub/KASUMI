import CaseForceCell
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The oriented flux of a P2 trace along a quadratic edge. -/
noncomputable section
namespace Kasumi.CaseForce.Patch

def Cubic (f : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, ∀ t : ℝ, f t = t^3*a + t^2*b + t*c + d

theorem simpson {f : ℝ → ℝ} (h : Cubic f) :
    6 * (∫ t in (0:ℝ)..1, f t) = f 0 + 4*f (1/2) + f 1 := by
  obtain ⟨a,b,c,d,h⟩ := h
  let g := fun t : ℝ => t^4*(a/4) + t^3*(b/3) + t^2*(c/2) + t*d
  have h₁ (t : ℝ) : HasDerivAt g (f t) t := by
    have e := ((((hasDerivAt_pow 4 t).mul_const (a/4)).add
      ((hasDerivAt_pow 3 t).mul_const (b/3))).add
      ((hasDerivAt_pow 2 t).mul_const (c/2))).add ((hasDerivAt_id' t).mul_const d)
    convert e using 1
    rw [h]
    norm_num
    ring
  have h₂ : Continuous f := by
    rw [funext h]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h₁ x)
    (h₂.intervalIntegrable _ _), h, h, h]
  dsimp only [g]
  ring

def trace (a m b t : ℝ) : ℝ :=
  (1-t)*(1-2*t)*a + 4*t*(1-t)*m + t*(2*t-1)*b

def tangent (a m b t : ℝ) : ℝ :=
  (4*t-3)*a + (4-8*t)*m + (4*t-1)*b

theorem tangent_deriv (a m b t : ℝ) :
    HasDerivAt (trace a m b) (tangent a m b t) t := by
  have h := hasDerivAt_id' t
  have e := ((((h.const_sub 1).mul ((h.const_mul 2).const_sub 1)).mul_const a).add
    (((h.const_mul 4).mul (h.const_sub 1)).mul_const m)).add
    ((h.mul ((h.const_mul 2).sub_const 1)).mul_const b)
  convert e using 1
  dsimp [tangent]
  ring


theorem product_cubic (a m b x n y : ℝ) :
    Cubic (fun t => trace a m b t * tangent x n y t) := by
  let d := 4*n-3*x-y
  let e := 4*x-8*n+4*y
  let p := 4*m-3*a-b
  let q := 2*a-4*m+2*b
  refine ⟨q*e, q*d+p*e, p*d+a*e,a*d,fun t => ?_⟩
  dsimp [trace,tangent,d,e,p,q]
  ring

def normalRate (a m b : Node) (t : ℝ) : ℝ :=
  trace a.u m.u b.u t * tangent a.y m.y b.y t -
  trace a.v m.v b.v t * tangent a.x m.x b.x t

theorem edge_integral (a m b : Node) :
    (edge a m b : ℝ) = 6 * ∫ t in (0:ℝ)..1, normalRate a m b t := by
  have h : Cubic (normalRate a m b) := by
    obtain ⟨a₁,b₁,c₁,d₁,h₁⟩ := product_cubic a.u m.u b.u a.y m.y b.y
    obtain ⟨a₂,b₂,c₂,d₂,h₂⟩ := product_cubic a.v m.v b.v a.x m.x b.x
    refine ⟨a₁-a₂,b₁-b₂,c₁-c₂,d₁-d₂,fun t => ?_⟩
    dsimp only at h₁ h₂
    rw [normalRate,h₁,h₂]
    ring
  rw [simpson h,edge]
  simp only [normalRate,trace,tangent]
  push_cast
  ring

def integrated (t : Tri) : ℝ :=
  (orient t : ℝ) * ((∫ x in (0:ℝ)..1, normalRate t.a t.ab t.b x) +
    (∫ x in (0:ℝ)..1, normalRate t.b t.bc t.c x) +
    (∫ x in (0:ℝ)..1, normalRate t.c t.ac t.a x))

theorem net_integral (t : Tri) :
    (netFlux t : ℝ) = 6 * integrated t := by
  simp only [netFlux,Int.cast_mul,Int.cast_add,edge_integral,integrated]
  ring

end Kasumi.CaseForce.Patch
#print axioms Kasumi.CaseForce.Patch.simpson
#print axioms Kasumi.CaseForce.Patch.tangent_deriv
#print axioms Kasumi.CaseForce.Patch.product_cubic
#print axioms Kasumi.CaseForce.Patch.edge_integral
#print axioms Kasumi.CaseForce.Patch.net_integral
