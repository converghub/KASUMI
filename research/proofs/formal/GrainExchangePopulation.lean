import GrainExchangeProjection

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! Lift a single rotating grain to an arbitrary finite family without
assuming that their sampled grid cells are disjoint. -/

abbrev Point (B : Type*) := B × Slot
variable {B : Type*} (g : B → Grain)
variable (z : B → Motion) (J : Point B → V)

def nodeMass (q : Point B) := massNode (g q.1)
def site (x : B → V) (q : Point B) := x q.1 + arm (g q.1) q.2
def siteVelocity (q : Point B) := rigid (g q.1) (z q.1) q.2
def collect (b : B) (k : Slot) := J (b,k)
def grainNext (b : B) := z b + response (g b) (collect J b)
def grainMomentum (b : B) := (g b).M • (z b).1
def grainMoment (x : B → V) (b : B) :=
  cross (x b) (grainMomentum g z b) + inertia (g b) (z b).2

theorem point_positive (q : Point B) : 0 < nodeMass g q := node_positive _

theorem body_linear (b : B) :
    grainMomentum g (grainNext g z J) b = grainMomentum g z b + ∑ k, J (b,k) := by
  have h := congrArg Prod.fst (response_solves (g b) (collect J b))
  simp only [gauge,resultant] at h
  simp only [grainMomentum,grainNext,Prod.fst_add,smul_add,h,collect]

theorem body_angular (x : B → V) (b : B) :
    grainMoment g (grainNext g z J) x b =
      grainMoment g z x b + ∑ k, cross (site g x (b,k)) (J (b,k)) := by
  have h := congrArg Prod.snd (response_solves (g b) (collect J b))
  simp only [gauge,resultant,collect] at h
  simp only [grainMoment,body_linear,cross_ra,cross_sum,site,cross_la,sum_add_distrib]
  simp only [grainNext,Prod.snd_add,inertia_add]
  rw [show inertia (g b) (response (g b) (collect J b)).2 =
      ∑ k, cross (arm (g b) k) (J (b,k)) from h]
  abel

variable [Fintype B]
def populationK := ∑ b, bodyK (g b) (z b)
def populationGap := ∑ b, rigidGap (g b) (collect J b)
def particleTotal := ∑ b, grainMomentum g z b
def particleTorque (x : B → V) := ∑ b, grainMoment g z x b

theorem population_gap_nn : 0 ≤ populationGap g J := by
  unfold populationGap
  exact sum_nonneg fun b _ => gap_positive _ _

theorem population_gap_zero : populationGap g J = 0 ↔
    ∀ b k, J (b,k) = massNode (g b) • rigid (g b) (response (g b) (collect J b)) k := by
  rw [populationGap,sum_eq_zero_iff_of_nonneg (fun _ _ => gap_positive _ _)]
  simp only [mem_univ,forall_const,gap_zero,collect]

theorem population_linear :
    particleTotal g (grainNext g z J) = particleTotal g z + ∑ q, J q := by
  rw [particleTotal,particleTotal,Fintype.sum_prod_type]
  simp only [body_linear,sum_add_distrib]

theorem population_angular (x : B → V) :
    particleTorque g (grainNext g z J) x =
      particleTorque g z x + ∑ q, cross (site g x q) (J q) := by
  rw [particleTorque,particleTorque,Fintype.sum_prod_type]
  simp only [body_angular,sum_add_distrib]

theorem population_gain :
    populationK g (grainNext g z J) - populationK g z =
      2 * (∑ q, dot (siteVelocity g z q) (J q)) +
      (∑ q, cost (nodeMass g q) (J q)) - populationGap g J := by
  rw [populationK,populationK,← sum_sub_distrib]
  simp only [grainNext,rigid_gain,sum_add_distrib,sum_sub_distrib,← mul_sum,
    Fintype.sum_prod_type (α₁:=B) (α₂:=Slot),siteVelocity,nodeMass,populationGap,collect]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.point_positive
#print axioms Kasumi.GrainExchange.body_linear
#print axioms Kasumi.GrainExchange.body_angular
#print axioms Kasumi.GrainExchange.population_gap_nn
#print axioms Kasumi.GrainExchange.population_gap_zero
#print axioms Kasumi.GrainExchange.population_linear
#print axioms Kasumi.GrainExchange.population_angular
#print axioms Kasumi.GrainExchange.population_gain
