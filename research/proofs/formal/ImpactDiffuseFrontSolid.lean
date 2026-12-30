import ImpactDiffuseFrontRegime
import ImpactReinforcedFrobenius
import ImpactGermElliptic

/-!
A compressible objective elastic energy. All entries of the deformation participate. The Piola
derivative contributes to both momentum and energy jumps.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Reinforced (Material frobenius_physical)
open CrystalStability (outer)
open Finset

variable (D : Regime)

def elasticLaw : Material where
  W := fun F => D.k*contract F F/2
  P := fun F i j => D.k*F i j
  potential := by
    intro F t B ht
    apply (((Reinforced.frobenius.potential F t B ht).const_mul D.k).div_const 2).congr_deriv
    simp only [contract,Reinforced.frobenius,Pi.smul_apply,smul_eq_mul,sum_div,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

theorem elastic_physical : Reinforced.Physical (elasticLaw D) := by
  refine ⟨(contDiff_const.mul frobenius_physical.smooth).div_const _,fun Q F hQ hJ => ?_,fun F => ?_⟩
  · exact congrArg (fun z : ℝ => D.k*z/2) (frobenius_physical.objective Q F hQ hJ)
  exact div_nonneg (mul_nonneg D.k_pos.le (frobenius_physical.nonneg F)) (by norm_num)

theorem elastic_energy (τ : ℝ) : (elasticLaw D).W (Rail.tilt τ 0) = D.k*(τ^2 + 2)/2 := by
  have h := Reinforced.frobenius_tilt τ 0
  norm_num at h
  exact congrArg (fun z : ℝ => D.k*z/2) h

def deformed (F : Mat) (a b : Vec) := CrystalStability.variation F a b

theorem rate (F : Mat) (a b : Vec) (t : ℝ) :
    HasDerivAt (fun s => (elasticLaw D).W (deformed F a b s))
      (contract ((elasticLaw D).P (deformed F a b t)) (outer a b)) t := by
  apply (elasticLaw D).potential
  intro i j
  apply (((hasDerivAt_id' t).mul_const (outer a b i j)).const_add (F i j)).congr_deriv
  exact one_mul _

theorem slope_elastic (F : Mat) (a b : Vec) :
    HasDerivAt (deriv (fun s => (elasticLaw D).W (deformed F a b s)))
      (D.k*contract (outer a b) (outer a b)) 0 := by
  rw [show deriv (fun s => (elasticLaw D).W (deformed F a b s)) =
      fun t => contract ((elasticLaw D).P (deformed F a b t)) (outer a b)
        from funext fun t => (rate D F a b t).deriv]
  simp only [contract,mul_sum]
  apply HasDerivAt.sum
  intro i _
  apply HasDerivAt.sum
  intro j _
  apply (((((hasDerivAt_id' (0:ℝ)).mul_const (outer a b i j)).const_add
    (F i j)).const_mul D.k).mul_const (outer a b i j)).congr_deriv
  ring

theorem rank_size (a b : Vec) :
    contract (outer a b) (outer a b) = dot a a * dot b b := by
  rw [mul_comm (dot a a)]
  simp only [contract,outer,dot,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem rank_positive {a : Vec} (ha : a ≠ 0) : 0 < dot a a := by
  by_contra! h
  have hz : dot a a = 0 := le_antisymm h (sum_nonneg (fun _ _ => mul_self_nonneg _))
  apply ha
  exact funext fun i => mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp hz i (mem_univ _))

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.elastic_physical
#print axioms Kasumi.Impact.Atlas.DiffuseFront.elastic_energy
#print axioms Kasumi.Impact.Atlas.DiffuseFront.rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.slope_elastic
#print axioms Kasumi.Impact.Atlas.DiffuseFront.rank_size
#print axioms Kasumi.Impact.Atlas.DiffuseFront.rank_positive
