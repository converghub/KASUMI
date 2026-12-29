import ImpactPopulationTree

/-! Complete caloric vector. Four channels stay fixed and shock gain transfers exactly to compression work. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {p : Mesh I} {A : Set X}
variable {J : Loads I} {C : Face I → I → Site}
variable {S : Set Plane} {t : ℝ} {F G H : Plane → ℝ}
variable {φ : Scalar}

omit [Fintype I] in
theorem fixed_slip (J : Loads I) (C : Face I → I → Site) (H : Plane → ℝ)
    (e : Face I) (i : I) : (alter J C H e i).slip = (J e i).slip := rfl

theorem work_source (J : Loads I) (C : Face I → I → Site) (H : Plane → ℝ) :
    pressure (alter J C H) = fun e => pressure J e + 1*total C H e := by
  ext e
  simp only [pressure,alter,move,total,one_mul,Finset.sum_add_distrib]

theorem shock_source (J : Loads I) (C : Face I → I → Site) (H : Plane → ℝ) :
    front (alter J C H) = fun e => front J e + (-1)*total C H e := by
  ext e
  simp only [front,alter,move,total,neg_one_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem work_eq (hu : RegularFaces (pressure J) p) (ht : traceable C p) (hp : Window φ)
    (hi : IntegrableOn H positive (population C p φ)) :
    Flow.work p (alter J C H) φ =
      Flow.work p J φ + ∫ q in positive, H q ∂population C p φ := by
  rw [Flow.work,Flow.work,work_source,sample_eq hu ht hp hi,one_mul,add_assoc]

theorem shock_eq (hu : RegularFaces (front J) p) (ht : traceable C p) (hp : Window φ)
    (hi : IntegrableOn H positive (population C p φ)) :
    heats p (alter J C H) φ 0 =
      heats p J φ 0 - ∫ q in positive, H q ∂population C p φ := by
  change surface p (front _) φ = surface p (front _) φ - _
  rw [shock_source,sample_eq hu ht hp hi,neg_one_mul,sub_eq_add_neg]

theorem other_eq (p : Mesh I) (J : Loads I) (C : Face I → I → Site) (H : Plane → ℝ)
    (φ : Scalar) (i : Fin 4) :
    heats p (alter J C H) φ i.succ = heats p J φ i.succ := by
  fin_cases i <;> rfl

theorem combined (h : MeasurableHeat p J) (ht : traceable C p) (hp : Window φ)
    (hi : IntegrableOn H positive (population C p φ)) :
    Flow.work p (alter J C H) φ + ∑ j, heats p (alter J C H) φ j =
      Flow.work p J φ + ∑ j, heats p J φ j := by
  rw [work_eq h.pressure ht hp hi, Fin.sum_univ_succ,Fin.sum_univ_succ (f := heats p J φ),
    shock_eq h.front ht hp hi]
  simp only [other_eq]
  ring

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.fixed_slip
#print axioms Kasumi.Impact.Atlas.Calorimetry.work_source
#print axioms Kasumi.Impact.Atlas.Calorimetry.shock_source
#print axioms Kasumi.Impact.Atlas.Calorimetry.work_eq
#print axioms Kasumi.Impact.Atlas.Calorimetry.shock_eq
#print axioms Kasumi.Impact.Atlas.Calorimetry.other_eq
#print axioms Kasumi.Impact.Atlas.Calorimetry.combined
