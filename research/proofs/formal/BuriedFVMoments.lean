import BuriedFVBox

/-! Two changes of variable, first to interior mass and then to the expanding layer in fixed reference coordinates. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

open intervalIntegral

def quad (c m n x : ℝ) := c+m*x+n*x^2
def antideriv (c m n u v x : ℝ) :=
  quad c m n u*x + (m+2*n*u)*v*x^2/2 + n*v^2*x^3/3

theorem affine_integral (c m n u v l h : ℝ) :
    (∫ x in l..h, quad c m n (u+v*x)) =
      antideriv c m n u v h - antideriv c m n u v l := by
  have hd (x : ℝ) : HasDerivAt (antideriv c m n u v) (quad c m n (u+v*x)) x := by
    have hx := hasDerivAt_id' x
    convert ((hx.const_mul (quad c m n u)).add
      (((hx.pow 2).const_mul ((m+2*n*u)*v)).div_const 2)).add
      (((hx.pow 3).const_mul (n*v^2)).div_const 3) using 1
    simp only [quad,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  exact integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by unfold quad; fun_prop : Continuous (fun x => quad c m n (u+v*x))).intervalIntegrable _ _)

theorem core_integral (c m n u α r h : ℝ) :
    transverseMass (quad c m n) α r u 0 h =
      quad c m n u*h + (m+2*n*u)*(α*r)*h^2/2 + n*(α*r)^2*h^3/3 := by
  unfold transverseMass transversal
  rw [affine_integral]
  simp [antideriv]

theorem outer_integral (c m n u r : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in (outer t)..2, quad c m n (u+thin t*(r*x-2*r))*thin t) =
      quad c m n u - (m+2*n*u)*r/2 + n*r^2/3 := by
  let f := fun x => thin t*(x-2)
  let G := fun a => quad c m n (u+r*a)
  have hf (x : ℝ) : HasDerivAt f (thin t) x := by
    simpa [f] using ((hasDerivAt_id' x).sub_const 2).const_mul (thin t)
  have hg : Continuous G := by unfold G quad; fun_prop
  have hl : f (outer t) = -1 := by
    unfold f outer
    linarith only [Buried.reciprocal ht]
  have hu : f 2 = 0 := by simp [f]
  have he : (fun x => quad c m n (u+thin t*(r*x-2*r))*thin t) =
      fun x => (G ∘ f) x*thin t := by
    ext x
    simp only [Function.comp_apply,G,f]
    ring_nf
  rw [he,integral_comp_mul_deriv (f:=f) (f':=fun _ => thin t) (fun x _ => hf x)
      continuousOn_const hg,hl,hu]
  unfold G
  rw [affine_integral]
  unfold antideriv
  ring

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.affine_integral
#print axioms Kasumi.BuriedFV.core_integral
#print axioms Kasumi.BuriedFV.outer_integral
