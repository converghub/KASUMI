import GrainExchangeGeometry

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! The instantaneous impulse response is a rigid least-squares projection.
All kinetic expressions in the formal development are twice the energy. -/

abbrev Motion := V × V
variable (g : Grain)

def invInertia (l : V) : V :=
  (transverse g)⁻¹ • l +
  (((axial g)⁻¹-(transverse g)⁻¹) * dot g.n l) • g.n

theorem axial_projection (w : V) : dot g.n (inertia g w) = axial g * dot g.n w := by
  rw [inertia,dot_right_add,dot_right_smul,dot_right_smul,g.normal]
  ring

theorem inverse_projection (l : V) : dot g.n (invInertia g l) = (axial g)⁻¹ * dot g.n l := by
  rw [invInertia,dot_right_add,dot_right_smul,dot_right_smul,g.normal]
  ring

theorem inertia_inverse (l : V) : inertia g (invInertia g l) = l := by
  have ha := (axial_positive g).ne'
  have ht := (transverse_positive g).ne'
  rw [inertia,inverse_projection,invInertia,smul_add,smul_smul,mul_inv_cancel₀ ht,
      one_smul,smul_smul,add_assoc,← add_smul]
  have h : transverse g * (((axial g)⁻¹ - (transverse g)⁻¹) * dot g.n l) +
      (axial g - transverse g) * ((axial g)⁻¹ * dot g.n l) = 0 := by
    field_simp
    ring
  rw [h,zero_smul,add_zero]

theorem inverse_inertia (w : V) : invInertia g (inertia g w) = w := by
  have ha := (axial_positive g).ne'
  have ht := (transverse_positive g).ne'
  rw [invInertia,axial_projection,inertia,smul_add,smul_smul,inv_mul_cancel₀ ht,
      one_smul,smul_smul,add_assoc,← add_smul]
  have h : (transverse g)⁻¹ * ((axial g - transverse g) * dot g.n w) +
      ((axial g)⁻¹ - (transverse g)⁻¹) * (axial g * dot g.n w) = 0 := by
    field_simp
    ring
  rw [h,zero_smul,add_zero]

theorem inertia_add (x y : V) : inertia g (x+y) = inertia g x + inertia g y := by
  rw [inertia,inertia,inertia,dot_right_add,smul_add,mul_add,add_smul]
  abel

def rigid (z : Motion) (q : Slot) : V := z.1 + cross z.2 (arm g q)
def metric (z y : Motion) : ℝ := g.M * dot z.1 y.1 + dot z.2 (inertia g y.2)
def bodyK (z : Motion) : ℝ := metric g z z

theorem rigid_add (z y : Motion) (q : Slot) :
    rigid g (z+y) q = rigid g z q + rigid g y q := by
  simp only [rigid,Prod.fst_add,Prod.snd_add,cross_la]
  abel

theorem sum_spin (w : V) : (∑ q, cross w (arm g q)) = 0 := by
  rw [← cross_sum,six_mean]
  simp [cross,funext_iff]

theorem spin_energy (u v : V) :
    (∑ q, massNode g * dot (cross u (arm g q)) (cross v (arm g q))) =
      dot u (inertia g v) := by
  rw [← six_inertia,dot_sum]
  exact sum_congr rfl fun q _ => by rw [dot_right_smul,dual u]

theorem six_metric (z y : Motion) :
    (∑ q, massNode g * dot (rigid g z q) (rigid g y q)) = metric g z y := by
  have h₁ : ∑ q, massNode g * dot z.1 (cross y.2 (arm g q)) = 0 := by
    rw [← mul_sum,← dot_sum,sum_spin,dot_zero_vec,mul_zero]
  have h₂ : ∑ q, massNode g * dot (cross z.2 (arm g q)) y.1 = 0 := by
    rw [← mul_sum,← sum_dot,sum_spin,comm,dot_zero_vec,mul_zero]
  simp only [rigid,dot_add,dot_right_add,mul_add,sum_add_distrib]
  rw [h₁,h₂,spin_energy,← sum_mul,six_mass]
  simp [metric]

theorem six_kinetic (z : Motion) :
    (∑ q, massNode g * dot (rigid g z q) (rigid g z q)) = bodyK g z := six_metric g z z

theorem kinetic_change (z dz : Motion) :
    bodyK g (z+dz) - bodyK g z = 2*metric g z dz + bodyK g dz := by
  rw [← six_kinetic,← six_kinetic,← six_metric,← six_kinetic]
  simp only [rigid_add,vector_sq,mul_add,sum_add_distrib]
  rw [mul_sum]
  have h : (∑ q, massNode g * (2 * dot (rigid g z q) (rigid g dz q))) =
      ∑ q, 2 * (massNode g * dot (rigid g z q) (rigid g dz q)) := by
    exact sum_congr rfl fun q _ => by ring
  rw [h]
  ring

def gauge (z : Motion) : Motion := (g.M • z.1,inertia g z.2)
def resultant (j : Slot → V) : Motion := (∑ q, j q,∑ q, cross (arm g q) (j q))
def response (j : Slot → V) : Motion :=
  (g.M⁻¹ • (resultant g j).1,invInertia g (resultant g j).2)

theorem response_solves (j : Slot → V) : gauge g (response g j) = resultant g j := by
  simp only [gauge,response,smul_smul,mul_inv_cancel₀ g.mass.ne',one_smul,inertia_inverse]

theorem response_unique (j : Slot → V) (z : Motion) : gauge g z = resultant g j ↔ z = response g j := by
  constructor
  · intro h
    rw [response,← h]
    simp only [gauge,smul_smul,inv_mul_cancel₀ g.mass.ne',one_smul,inverse_inertia]
  · rintro rfl
    exact response_solves _ _

theorem response_work (j : Slot → V) (z : Motion) :
    metric g z (response g j) = ∑ q, dot (rigid g z q) (j q) := by
  have h := response_solves g j
  have hp := congrArg Prod.fst h
  have hw := congrArg Prod.snd h
  simp only [gauge,resultant] at hp hw
  rw [metric,← dot_right_smul, hp,hw,dot_sum,dot_sum,← sum_add_distrib]
  exact sum_congr rfl fun q _ => by rw [rigid,dot_add,dual]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.axial_projection
#print axioms Kasumi.GrainExchange.inverse_projection
#print axioms Kasumi.GrainExchange.inertia_inverse
#print axioms Kasumi.GrainExchange.inverse_inertia
#print axioms Kasumi.GrainExchange.inertia_add
#print axioms Kasumi.GrainExchange.rigid_add
#print axioms Kasumi.GrainExchange.sum_spin
#print axioms Kasumi.GrainExchange.spin_energy
#print axioms Kasumi.GrainExchange.six_metric
#print axioms Kasumi.GrainExchange.six_kinetic
#print axioms Kasumi.GrainExchange.kinetic_change
#print axioms Kasumi.GrainExchange.response_solves
#print axioms Kasumi.GrainExchange.response_unique
#print axioms Kasumi.GrainExchange.response_work
