import sweep_line

/-! A symmetric formula for the divided difference. No division by
the proposed displacement is needed, even for an exactly stationary node. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Coupled hiding elastic

def force (e : Element) (x : ℝ) :=
  let H := dyad e.u e.n
  let F := e.F
  let G := segment F H x
  let j := root (J e 0)
  let r := root (J e x)
  let I := contract F F
  let L := contract G G
  let D := J e 1 - J e 0
  let V := contract (F+G) H
  e.k*(((I+L)/3-(j^2+r^2)/2)*V - (I+L)/2 * D*(j+r)/(j^2+j*r+r^2)) +
    e.p*D*(1-1/(J e 0*J e x))

theorem dyad_norm_increment (F H : Mat) (x : ℝ) :
    contract (F + segment F H x) H * x =
    contract (segment F H x) (segment F H x) - contract F F := by
  simp only [segment,contract,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem shear_increment {x j r I L D V : ℝ} (hj : 0 < j) (hr : 0 < r)
    (hd : D*x = r^3-j^3) (hv : V*x = L-I) :
    (((I+L)/3-(j^2+r^2)/2)*V - (I+L)/2 * D*(j+r)/(j^2+j*r+r^2)) * x =
    L*(L - 3*r^2)/3 - I*(I - 3*j^2)/3 := by
  have he : D*(j+r)/(j^2+j*r+r^2) * x = r^2-j^2 := by
    rw [div_mul_eq_mul_div,mul_right_comm D,hd]
    apply (div_eq_iff (by positivity : j^2+j*r+r^2 ≠ 0)).mpr
    ring
  rw [sub_mul,mul_assoc _ V,hv,mul_assoc ((I+L)/2) D (j+r),mul_div_assoc,
    mul_assoc ((I+L)/2),he]
  ring

theorem pressure_increment {x A B D : ℝ} (p : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hd : D*x = B-A) :
    p*D*(1-1/(A*B))*x = (p/B+p*B)-(p/A+p*A) := by
  rw [mul_right_comm (p*D),mul_assoc p D x,hd]
  field_simp
  ring

theorem force_work {e : Element} {x : ℝ} (h : 0 < J e x) :
    force e x * x = W e x - W e 0 := by
  have hd : (J e 1 - J e 0)*x = J e x - J e 0 := by
    simpa only [sub_zero] using (increment e 0 x).symm
  have hc : (J e 1 - J e 0)*x = (root (J e x))^3 - (root (J e 0))^3 := by
    rwa [root_cube,root_cube]
  have hs := shear_increment (root_positive (positive e)) (root_positive h)
    hc (dyad_norm_increment e.F (dyad e.u e.n) x)
  have hp := pressure_increment e.p (positive e) h hd
  have hz : segment e.F (dyad e.u e.n) 0 = e.F := by simp [segment]
  unfold force
  dsimp only
  rw [add_mul,mul_assoc e.k,hs,hp,W,W,hz,quartic,quartic,root_cube,root_cube,excess,excess]
  ring

theorem stress_scalar {j : ℝ} (k p I D C : ℝ) (hj : 0 < j) :
    k*(((I+I)/3-(j^2+j^2)/2)*(2*C) - (I+I)/2 * D*(j+j)/(j^2+j*j+j^2)) +
      p*D*(1-1/(j^3*j^3)) =
      k*((2*I/3-j^2)*(2*C) - 2*I/(3*j)*D) - p/j^6*D + p*D := by
  rw [show j^2+j*j+j^2 = 3*j^2 by ring]
  field_simp
  ring

theorem force_zero (e : Element) : force e 0 = stress e 0 := by
  have hz : segment e.F (dyad e.u e.n) 0 = e.F := by simp [segment]
  have hc : contract (Impact.Solid.cofactor e.F) (dyad e.u e.n) = J e 1 - J e 0 := by
    simpa only [J,segment,zero_smul,one_smul,add_zero] using det_line e.F e.u e.n 0
  have hh (F H : Mat) : contract (F+F) H = 2*contract F H := by
    simp [contract,add_mul,Finset.sum_add_distrib,two_mul]
  have hs := stress_scalar e.k e.p (contract e.F e.F) (J e 1 - J e 0)
    (contract e.F (dyad e.u e.n)) (root_positive (positive e))
  rw [root_cube] at hs
  unfold force stress
  dsimp only
  rw [hz,hh,quartic_contract,hc,quarticLinear]
  exact hs

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.dyad_norm_increment
#print axioms Kasumi.FreeBoundary.Material.Sweep.shear_increment
#print axioms Kasumi.FreeBoundary.Material.Sweep.pressure_increment
#print axioms Kasumi.FreeBoundary.Material.Sweep.force_work
#print axioms Kasumi.FreeBoundary.Material.Sweep.stress_scalar
#print axioms Kasumi.FreeBoundary.Material.Sweep.force_zero
