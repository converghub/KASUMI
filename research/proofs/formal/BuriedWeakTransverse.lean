import BuriedWeakSpaceTest

/-! Two transverse fluxes. Y may vary with z. The z-directed pressure force is not dropped, although it is constant across the section. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
variable (B : Rect) (φ : Test4) (t x : ℝ)

def yJump (Y : ℝ → ℝ) :=
  ∫ z in B.z₀..B.z₁, Y z*(φ.val ((t,x),(B.y₁,z))-φ.val ((t,x),(B.y₀,z)))
def zJump (Z : ℝ) :=
  ∫ y in B.y₀..B.y₁, Z*(φ.val ((t,x),(y,B.z₁))-φ.val ((t,x),(y,B.z₀)))

theorem yFTC (z : ℝ) :
    (∫ y in B.y₀..B.y₁, partialAt φ ey ((t,x),(y,z))) =
      φ.val ((t,x),(B.y₁,z))-φ.val ((t,x),(B.y₀,z)) := by
  have hc : Continuous (fun y => partialAt φ ey ((t,x),(y,z))) :=
    (derivative_cont φ ey).comp ((continuous_const (y:=(t,x))).prodMk
      (continuous_id.prodMk (continuous_const (y:=z))))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => y_derivative φ t x y z) (hc.intervalIntegrable _ _)

theorem zFTC (y : ℝ) :
    (∫ z in B.z₀..B.z₁, partialAt φ ez ((t,x),(y,z))) =
      φ.val ((t,x),(y,B.z₁))-φ.val ((t,x),(y,B.z₀)) := by
  have hc : Continuous (fun z => partialAt φ ez ((t,x),(y,z))) :=
    (derivative_cont φ ez).comp ((continuous_const (y:=(t,x))).prodMk
      ((continuous_const (y:=y)).prodMk continuous_id))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => z_derivative φ t x y z) (hc.intervalIntegrable _ _)

theorem tangential (Y : ℝ → ℝ) (hY : Continuous Y) :
    across B (fun u => Y u.2 * partialAt φ ey ((t,x),u)) = yJump B φ t x Y := by
  have hc := (hY.comp continuous_snd).mul
    ((derivative_cont φ ey).comp ((continuous_const (y:=(t,x))).prodMk continuous_id))
  rw [across,Rectangle.swap B.hy B.hz (P:=fun y z => Y z*partialAt φ ey ((t,x),(y,z)))
    hc.continuousOn]
  simp only [intervalIntegral.integral_const_mul,yFTC,yJump]

theorem lateral (Z : ℝ) :
    across B (fun u => Z * partialAt φ ez ((t,x),u)) = zJump B φ t x Z := by
  simp only [across,intervalIntegral.integral_const_mul,zFTC,zJump]

theorem lateral_balance (f : Cross → ℝ) (Y : ℝ → ℝ) (Z : ℝ)
    (hf : Continuous f) (hY : Continuous Y) :
    across B (fun u => f u + Y u.2 * partialAt φ ey ((t,x),u) +
      Z * partialAt φ ez ((t,x),u)) =
      across B f + (yJump B φ t x Y + zJump B φ t x Z) := by
  have hc : Continuous (fun u : Cross => Y u.2 * partialAt φ ey ((t,x),u)) :=
    (hY.comp continuous_snd).mul
      ((derivative_cont φ ey).comp ((continuous_const (y:=(t,x))).prodMk continuous_id))
  have hd : Continuous (fun u : Cross => Z * partialAt φ ez ((t,x),u)) :=
    continuous_const.mul
      ((derivative_cont φ ez).comp ((continuous_const (y:=(t,x))).prodMk continuous_id))
  rw [across_add B (hf.add hc) hd,across_add B hf hc,tangential B φ t x Y hY,
    lateral,add_assoc]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.yFTC
#print axioms Kasumi.BuriedWeak.zFTC
#print axioms Kasumi.BuriedWeak.tangential
#print axioms Kasumi.BuriedWeak.lateral
#print axioms Kasumi.BuriedWeak.lateral_balance
