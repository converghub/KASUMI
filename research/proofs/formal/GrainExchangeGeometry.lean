import GrainExchangeVectors

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! An axisymmetric, homogeneous body in a frozen pose. The six-point rule
uses columns of the positive shape matrix, so it needs no tangent frame. -/

structure Grain where
  M : ℝ
  a : ℝ
  c : ℝ
  n : V
  mass : 0 < M
  equator : 0 < a
  pole : 0 < c
  normal : dot n n = 1

abbrev Slot := Axis × Bool
variable (g : Grain)
def massNode : ℝ := g.M/6
def shape (v : V) : V := g.a • v + ((g.c-g.a)*dot g.n v) • g.n
def lengthFactor (s : Bool) : ℝ :=
  if s then Real.sqrt (3/5) else -Real.sqrt (3/5)
def arm (q : Slot) : V := lengthFactor q.2 • shape g (unit q.1)

theorem node_positive : 0 < massNode g := div_pos g.mass (by norm_num)

theorem factor_sq (s : Bool) : lengthFactor s ^ 2 = 3/5 := by
  cases s <;> simp only [lengthFactor,if_true,Bool.false_eq_true,if_false,neg_sq,Real.sq_sqrt (show (0:ℝ) ≤ 3/5 by norm_num)]

theorem shape_adjoint (x y : V) : dot (shape g x) y = dot x (shape g y) := by
  rw [shape,shape,dot_add,dot_smul,dot_smul,dot_right_add,
    dot_right_smul,dot_right_smul,comm x g.n]
  ring

theorem shape_cov (x y : V) :
    dot (shape g x) (shape g y) =
      g.a^2*dot x y + (g.c^2-g.a^2)*dot g.n x*dot g.n y := by
  simp only [shape,dot_add,dot_smul,dot_right_add,dot_right_smul,g.normal,comm x g.n]
  ring

theorem six_mass : (∑ _ : Slot, massNode g) = g.M := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_three,massNode]
  ring

theorem six_centroid : (∑ q : Slot, massNode g • arm g q) = 0 := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool,arm,lengthFactor]

theorem six_mean : (∑ q : Slot, arm g q) = 0 := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool,arm,lengthFactor]

theorem arm_component (q : Slot) (v : V) :
    dot (arm g q) v = lengthFactor q.2 * shape g v q.1 := by
  rw [arm,dot_smul,shape_adjoint,dot_axis]

theorem six_covariance (x y : V) :
    (∑ q, massNode g * dot (arm g q) x * dot (arm g q) y) =
      g.M/5 * (g.a^2*dot x y + (g.c^2-g.a^2)*dot g.n x*dot g.n y) := by
  rw [← shape_cov,Fintype.sum_prod_type,dot,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [Fintype.sum_bool]
  simp only [arm_component,massNode,lengthFactor,if_true,Bool.false_eq_true,if_false]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3/5 by norm_num)
  linear_combination (g.M/3*shape g x i*shape g y i) * hs

theorem six_trace :
    (∑ q, massNode g * dot (arm g q) (arm g q)) =
      g.M/5 * (2*g.a^2+g.c^2) := by
  have h (q : Slot) : massNode g * dot (arm g q) (arm g q) =
      ∑ k, massNode g * dot (arm g q) (unit k) * dot (arm g q) (unit k) := by
    simp only [comm (arm g q) (unit _),dot_axis]
    simp only [dot,mul_sum,mul_assoc]
  simp only [h]
  rw [sum_comm]
  simp only [six_covariance,comm g.n (unit _),dot_axis,unit,if_true]
  rw [← mul_sum]
  have H : ∑ k, g.n k * g.n k = 1 := g.normal
  rw [sum_add_distrib]
  have hh : ∑ k, (g.c^2-g.a^2) * g.n k * g.n k =
      g.c^2-g.a^2 := by simp only [mul_assoc,← mul_sum,H,mul_one]
  rw [hh,Fin.sum_univ_three]
  ring

def transverse := g.M*(g.a^2+g.c^2)/5
def axial := g.M*(2*g.a^2)/5
def inertia (w : V) : V :=
  transverse g • w + ((axial g-transverse g)*dot g.n w) • g.n

theorem transverse_positive : 0 < transverse g := by
  have := g.equator
  have := g.pole
  have := g.mass
  unfold transverse
  positivity

theorem axial_positive : 0 < axial g := by
  have := g.equator
  have := g.mass
  unfold axial
  positivity

theorem inertia_axial : inertia g g.n = axial g • g.n := by
  rw [inertia,g.normal,mul_one,← add_smul,add_sub_cancel]

theorem inertia_transverse {v : V} (h : dot g.n v = 0) :
    inertia g v = transverse g • v := by simp [inertia,h]

theorem six_inertia (w : V) :
    (∑ q, massNode g • cross (arm g q) (cross w (arm g q))) = inertia g w := by
  apply vector_ext
  intro x
  rw [dot_sum,inertia,dot_right_add,dot_right_smul,dot_right_smul,comm x g.n]
  have h (r : V) :
      dot x (massNode g • cross r (cross w r)) =
        massNode g * dot r r * dot x w - massNode g * dot r x * dot r w := by
    rw [cross_axial,dot_right_smul,dot_right_sub,dot_right_smul,dot_right_smul,comm x r]
    ring
  simp only [h,sum_sub_distrib,← sum_mul _ _ (dot x w)]
  rw [six_trace,six_covariance]
  unfold axial transverse
  ring

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.node_positive
#print axioms Kasumi.GrainExchange.factor_sq
#print axioms Kasumi.GrainExchange.shape_adjoint
#print axioms Kasumi.GrainExchange.shape_cov
#print axioms Kasumi.GrainExchange.six_mass
#print axioms Kasumi.GrainExchange.six_centroid
#print axioms Kasumi.GrainExchange.six_mean
#print axioms Kasumi.GrainExchange.arm_component
#print axioms Kasumi.GrainExchange.six_covariance
#print axioms Kasumi.GrainExchange.six_trace
#print axioms Kasumi.GrainExchange.transverse_positive
#print axioms Kasumi.GrainExchange.axial_positive
#print axioms Kasumi.GrainExchange.inertia_axial
#print axioms Kasumi.GrainExchange.inertia_transverse
#print axioms Kasumi.GrainExchange.six_inertia
