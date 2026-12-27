import GrainExchangeRigid

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! Uniform volume in normalized spherical coordinates. The angular
integrand below groups the four azimuthal quadrants and both hemispheres.
A point and its antipode are paired before integration. -/

abbrev Bilinear3 := V →ₗ[ℝ] V →ₗ[ℝ] ℝ
def EvenPart (f : V → ℝ) (c : ℝ) (Q : Bilinear3) :=
  ∀ r, (f r + f (-r)) / 2 = c + Q r r
def compass (x y z : V) (a b d : ℝ) := a • x + b • y + d • z
def antipodal (f : V → ℝ) (v : V) := (f v + f (-v))/2
def quadrants (f : V → ℝ) (x y z : V) (a b d : ℝ) :=
  (antipodal f (compass x y z a b d) +
   antipodal f (compass x y z (-b) a d) +
   antipodal f (compass x y z (-a) (-b) d) +
   antipodal f (compass x y z b (-a) d))/4

variable (f : V → ℝ) (c : ℝ) (Q : Bilinear3)

theorem compass_pair (h : EvenPart f c Q) (x y z : V) (a b d : ℝ) :
    antipodal f (compass x y z a b d) + antipodal f (compass x y z (-a) (-b) d) =
      2*c + 2*a^2*Q x x + 2*b^2*Q y y + 2*d^2*Q z z + 2*a*b*(Q x y + Q y x) := by
  rw [antipodal,antipodal,h,h]
  simp only [compass,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem even_quadrants (h : EvenPart f c Q) (x y z : V) (a b d : ℝ) :
    quadrants f x y z a b d =
      c + (a^2+b^2)/2 * (Q x x + Q y y) + d^2 * Q z z := by
  have h' := compass_pair f c Q h x y z (-b) a d
  rw [neg_neg] at h'
  rw [quadrants]
  linarith only [h',compass_pair f c Q h x y z a b d]

def column (g : Grain) (i : Axis) := shape g (unit i)
def momentTrace (g : Grain) (Q : Bilinear3) :=
  Q (column g 0) (column g 0) + Q (column g 1) (column g 1) + Q (column g 2) (column g 2)

variable (g : Grain)
theorem antipodal_point (h : EvenPart f c Q) (i : Axis) :
    massNode g * f (arm g (i,true)) + massNode g * f (arm g (i,false)) =
      (g.M/3) * (c + 3/5 * Q (column g i) (column g i)) := by
  have hz : arm g (i,false) = -arm g (i,true) := by simp [arm,lengthFactor]
  have hv := h (arm g (i,true))
  have hs : Q (arm g (i,true)) (arm g (i,true)) =
      3/5 * Q (column g i) (column g i) := by
    change Q (lengthFactor true • column g i) (lengthFactor true • column g i) = _
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,factor_sq]
  rw [hs] at hv
  rw [hz,massNode]
  linarith only [congrArg (g.M * ·) hv]

theorem support_quadratic (h : EvenPart f c Q) :
    (∑ q, massNode g * f (arm g q)) = g.M * (c + momentTrace g Q / 5) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,antipodal_point _ _ _ g h]
  rw [Fin.sum_univ_three,momentTrace]
  ring

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.compass_pair
#print axioms Kasumi.GrainExchange.even_quadrants
#print axioms Kasumi.GrainExchange.antipodal_point
#print axioms Kasumi.GrainExchange.support_quadratic
