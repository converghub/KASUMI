import ImpactDiffuseFrontMaterial

/-!
A point value cannot be constrained by finitely many atomless moments, even when the
perturbation must have compact smooth support in an arbitrarily small prescribed open set.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Observation

variable {ι : Type} [Fintype ι] (M : ι → Measure Plane) [∀ i, IsFiniteMeasure (M i)]
variable {V : Set Plane} {p : Plane}

theorem point_mass (h : p ∈ V) :
    Allowed M V (fun i => (M i).real {p}) := by
  intro w hw
  have hi : {p} ⊆ V := singleton_subset_iff.mpr h
  have he := congrArg (fun μ : Measure Plane => μ {p}) hw
  simp only [Measure.restrict_apply (measurableSet_singleton p),inter_eq_self_of_subset_left hi] at he
  have hg (i : ι) : Integrable (({p} : Set Plane).indicator (fun _ => (1:ℝ))) (M i) :=
    (integrable_const _).indicator (measurableSet_singleton p)
  simpa only [moment,integral_indicator (measurableSet_singleton p),setIntegral_const,smul_eq_mul,
    mul_one,Measure.real,he,sub_self] using dot_moment M w hg

theorem invisible_point [∀ i, NoAtoms (M i)] (hv : IsOpen V) (hp : p ∈ V) :
    ∃ H : Plane → ℝ, Observation.Probe V H ∧ H p = 1 ∧ ∀ i, moment M H i = 0 := by
  let N : Option ι → Measure Plane := fun j => Option.elim j (Measure.dirac p) M
  haveI : ∀ i, IsFiniteMeasure (N i) := by
    intro i
    cases i with
    | none => exact inferInstanceAs (IsFiniteMeasure (Measure.dirac p))
    | some i => exact inferInstanceAs (IsFiniteMeasure (M i))
  obtain ⟨H,hH,hm⟩ := (synthesize N hv).mp (point_mass N hp)
  refine ⟨H,hH,?_,fun i => ?_⟩
  · have he : (∫ q, H q ∂Measure.dirac p) = (Measure.dirac p).real {p} := congrFun hm none
    simpa [Measure.real] using he
  have he : moment M H i = (M i).real {p} := congrFun hm (some i)
  simpa [Measure.real] using he

variable {n : ℕ} (q : Fin n → Plane)

def chamber (i : Fin n) : Set Plane :=
  ⋂ j : Fin n, ⋂ _ : j ≠ i, {x | dist x (q i) < dist x (q j)}

theorem open_chamber (i : Fin n) : IsOpen (chamber q i) :=
  isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

theorem centered (hi : Function.Injective q) (i : Fin n) : q i ∈ chamber q i := by
  simp only [chamber,mem_iInter,mem_setOf_eq,dist_self]
  exact fun j hj => dist_pos.mpr (fun he => hj (hi he.symm))

theorem separated {i j : Fin n} (h : i ≠ j) : Disjoint (chamber q i) (chamber q j) := by
  apply disjoint_left.mpr
  intro x h₁ h₂
  simp only [chamber,mem_iInter,mem_setOf_eq] at h₁ h₂
  exact (h₁ j h.symm).asymm (h₂ i h)

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.point_mass
#print axioms Kasumi.Impact.Atlas.DiffuseFront.invisible_point
#print axioms Kasumi.Impact.Atlas.DiffuseFront.open_chamber
#print axioms Kasumi.Impact.Atlas.DiffuseFront.centered
#print axioms Kasumi.Impact.Atlas.DiffuseFront.separated
