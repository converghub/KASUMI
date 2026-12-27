import PressureWorkCertificate

/-! The feasible lift is on a sphere with known center. A pressure trial and a balanced flux certificate both enter the radius. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u : Vec E} {p q : Vec V} {x : Joint V E}
  (hx : Carries g u p x) (hq : Solves g u q)

def target (x : Joint V E) (v : Vec V) := ((1/2:ℝ) • (x+lift g v))
def mismatch (x : Joint V E) (v : Vec V) := square g (x-lift g v)
omit [Fintype V] [Fintype E] in
theorem target_apply (v : Vec V) : target g x v = ((1/2:ℝ) • (x+lift g v)) := rfl

include hx hq
theorem circle (v : Vec V) :
    square g (lift g (q-p)-target g x v) = mismatch g x v/4 := by
  let b := x-lift g (q-p)
  let a := lift g (q-p)-lift g v
  have he : lift g (q-p)-target g x v = (1/2:ℝ) • (a-b) := by
    unfold target a b
    module
  have hz : pair g a b=0 := by
    rw [show a=lift g (q-p-v) from (map_sub _ _ _).symm]
    exact orthogonal g hx hq _
  rw [he,square_scalar,mismatch,show x-lift g v=a+b by unfold a b; abel,
    square_add,square_sub,hz]
  ring

theorem goal (v : Vec V) (z : Joint V E) :
    |pair g z (lift g (q-p))-pair g z (target g x v)| ≤
      Real.sqrt (square g z * mismatch g x v)/2 := by
  have hh := schwarz_sq g z (lift g (q-p)-target g x v)
  rw [circle g hx hq,map_sub] at hh
  rw [le_div_iff₀ (by norm_num),←Real.sqrt_sq (mul_nonneg (abs_nonneg _) (by norm_num))]
  apply Real.sqrt_le_sqrt
  rw [mul_pow,sq_abs]
  linarith

theorem lower_upper (v : Vec V) :
    variation g u p v ≤ energy g (q-p) ∧ energy g (q-p) ≤ square g x ∧
    square g x-variation g u p v = mismatch g x v :=
  ⟨lower_pressure g _ _ hq v,error_upper g hx hq,(dual_gap g hx v).symm⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.target_apply
#print axioms Kasumi.PressureWork.circle
#print axioms Kasumi.PressureWork.goal
#print axioms Kasumi.PressureWork.lower_upper
