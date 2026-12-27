import BuriedWeakJet
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace Kasumi.BuriedWeak
open Set
abbrev Test := Jet (Set.univ : Set ℝ)

theorem planar_grad (A : (ℝ × ℝ) →L[ℝ] ℝ) (u v : ℝ) :
    A (u,v) = A (1,0)*u+A (0,1)*v := by
  calc
    _ = A (u • ((1,0) : ℝ × ℝ) + v • ((0,1) : ℝ × ℝ)) := by
        congr 1
        simp [Prod.smul_mk,Prod.mk_add_mk]
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring

def test2 (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) : Test where
  val t x := f (t,x)
  dt t x := fderiv ℝ f (t,x) (1,0)
  dx t x := fderiv ℝ f (t,x) (0,1)
  cv _ _ _ := hf.continuous.continuousAt
  ct _ _ _ := ((hf.continuous_fderiv le_rfl).clm_apply (continuous_const (y:=(1,0)))).continuousAt
  cx _ _ _ := ((hf.continuous_fderiv le_rfl).clm_apply (continuous_const (y:=(0,1)))).continuousAt
  chain := by
    intro a b z v w _ ha hb
    rw [←planar_grad]
    exact ((hf.differentiable le_rfl (a z,b z)).hasFDerivAt).comp_hasDerivAt
      (f:=fun s => (a s,b s)) z (ha.prodMk hb)

theorem test2_val {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t x : ℝ) :
    (test2 f hf).val t x = f (t,x) := rfl

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.planar_grad
#print axioms Kasumi.BuriedWeak.test2_val
