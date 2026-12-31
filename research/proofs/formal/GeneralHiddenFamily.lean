import GeneralHiddenFlux
import GeneralNetwork

/-! Four pairs with fixed moduli 0, 1, 1, 2. The two outer pairs
have shear rates ±b, and the two middle pairs have shear rates ±c. -/
noncomputable section
namespace Kasumi.General.Hidden
open Coupled Finset

abbrev I := Fin 4 × Bool
def modulus (i : Fin 4) : ℝ := if i = 0 then 0 else if i = 3 then 2 else 1
def solid (i : I) : Bool := decide (i.1 ≠ 0)
def slope (b c : ℝ) (i : I) : ℝ :=
  let d := if i.1 = 0 ∨ i.1 = 3 then b else c
  if i.2 then d else -d

def mix (b c U : ℝ) (i : I) := Shear.field (modulus i.1) (slope b c i) U

def trial (b c U : ℝ) (x : X) (i : I) : Bulk.Point :=
  ⟨mix b c U i, x, 0, 0⟩

variable (b c U : ℝ) (i : I) (x : X)

theorem liquid_iff : solid i = false ↔ modulus i.1 = 0 := by
  rcases i with ⟨k, r⟩
  fin_cases k <;> simp +decide [solid, modulus]

theorem fixed_material (d e V : ℝ) :
    (mix b c U i).W = (mix d e V i).W ∧
    (mix b c U i).ρ = (mix d e V i).ρ ∧
    (mix b c U i).pressure = (mix d e V i).pressure ∧
    (mix b c U i).q = (mix d e V i).q :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem same_viscosity (j l : Axis) :
    (mix b c U i).τ x j l =
    (mix b c U i).grad x j l + (mix b c U i).grad x l j := by
  simp only [mix, Shear.grad]
  simp only [Shear.field, mul_add]

theorem mix_laws : (trial b c U x i).Laws := Shear.laws _ _ _ _

theorem mix_positive (ht : 0 ≤ x 0) : 0 < (mix b c U i).e x :=
  Shear.positive _ _ _ _ ht

theorem mix_orientation : jac ((mix b c U i).F x) = 1 := Shear.orientation _ _ _ _

theorem mix_compression : (trial b c U x i).compression = 0 :=
  Shear.compression _ _ _ _

theorem mix_viscous : (trial b c U x i).viscous = (slope b c i)^2 :=
  Shear.viscous _ _ _ _

theorem mix_fluid : loss (trial b c U x) solid false = 2 * b^2 := by
  simp +decide [loss, mix_viscous, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fintype.sum_bool, solid, slope]
  ring

theorem mix_solid : loss (trial b c U x) solid true = 2 * b^2 + 4 * c^2 := by
  simp +decide [loss, mix_viscous, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fintype.sum_bool, solid, slope]
  ring

/-- Every scalar in the given observation class factors through a
single parameter in addition to the common translation. -/
theorem factors {J : Bulk.Field → ℝ} (h : Visible U J) :
    ∃ α β : ℝ, ∀ d e : ℝ, (∑ l, J (mix d e U l)) = α + (d^2 + e^2)*β := by
  obtain ⟨hm, α, β, hv⟩ := h
  refine ⟨4 * α, 2 * β, fun d e => ?_⟩
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [Fintype.sum_bool]
  change J (Shear.field 0 d U) + J (Shear.field 0 (-d) U) +
    (J (Shear.field 1 e U) + J (Shear.field 1 (-e) U)) +
    (J (Shear.field 1 e U) + J (Shear.field 1 (-e) U)) +
    (J (Shear.field 2 d U) + J (Shear.field 2 (-d) U)) = _
  linarith only [hm d, hm (-d), hv d, hv e]

theorem scalar_same {d e : ℝ} (h : b^2+c^2=d^2+e^2) {J : Bulk.Field → ℝ}
    (v : Visible U J) : ∑ l, J (mix b c U l) = ∑ l, J (mix d e U l) := by
  obtain ⟨_, _, hf⟩ := factors U v
  rw [hf, hf, h]

/-- Every individual pair has identical tagged mass, Piola and
deformation-transport fluxes across different allocations. -/
theorem pair_const (l : Fin 4) {J : Bulk.Field → ℝ}
    (h : ∀ a : ℝ, J (Shear.field (modulus l) a U) +
       J (Shear.field (modulus l) (-a) U) = 2 * J (Shear.field (modulus l) 0 U)) :
    (∑ r, J (mix b c U (l, r))) = 2 * J (Shear.field (modulus l) 0 U) := by
  rw [Fintype.sum_bool]
  exact h (if l = 0 ∨ l = 3 then b else c)

theorem pair_mass (l : Fin 4) (k : Slot) :
    (∑ r, (mix b c U (l, r)).mass k x) = 2 * (Shear.field (modulus l) 0 U).mass k x := by
  refine pair_const b c U l (J := fun f => f.mass k x) ?_
  intro a
  cases k using Fin.cases with
  | zero => norm_num [Bulk.Field.mass, Shear.field]
  | succ j =>
    simp only [Bulk.Field.mass, Fin.cases_succ]
    by_cases hj : j = 0 <;> simp [Shear.field, hj]
    ring

theorem pair_column (l : Fin 4) (i : Axis) (k : Slot) :
    (∑ r, (mix b c U (l, r)).column i k x) =
      2 * (Shear.field (modulus l) 0 U).column i k x := by
  refine pair_const b c U l (J := fun f => f.column i k x) ?_
  intro a
  cases k using Fin.cases <;> simp [Bulk.Field.column, Shear.field, shearMap]
  ring

theorem pair_evolution (l : Fin 4) (i j : Axis) (k : Slot) :
    (∑ r, (mix b c U (l, r)).evolution i j k x) =
      2 * (Shear.field (modulus l) 0 U).evolution i j k x := by
  refine pair_const b c U l (J := fun f => f.evolution i j k x) ?_
  intro a
  cases k using Fin.cases with
  | zero =>
    simp [Bulk.Field.evolution, Bulk.Field.mass, Bulk.Field.column, Shear.field, shearMap]
    ring
  | succ m =>
    simp only [Bulk.Field.evolution, Bulk.Field.mass, Bulk.Field.column, Fin.cases_succ]
    by_cases hi : i = 0 <;> by_cases hm : m = 0 <;>
      simp only [Shear.field, shearMap, shearGrad, hi, hm, if_true, if_false, and_false,
        false_and, one_mul, zero_mul, mul_zero] <;> ring

end Kasumi.General.Hidden
#print axioms Kasumi.General.Hidden.liquid_iff
#print axioms Kasumi.General.Hidden.fixed_material
#print axioms Kasumi.General.Hidden.same_viscosity
#print axioms Kasumi.General.Hidden.mix_laws
#print axioms Kasumi.General.Hidden.mix_positive
#print axioms Kasumi.General.Hidden.mix_orientation
#print axioms Kasumi.General.Hidden.mix_compression
#print axioms Kasumi.General.Hidden.mix_viscous
#print axioms Kasumi.General.Hidden.mix_fluid
#print axioms Kasumi.General.Hidden.mix_solid
#print axioms Kasumi.General.Hidden.factors
#print axioms Kasumi.General.Hidden.scalar_same
#print axioms Kasumi.General.Hidden.pair_const
#print axioms Kasumi.General.Hidden.pair_mass
#print axioms Kasumi.General.Hidden.pair_column
#print axioms Kasumi.General.Hidden.pair_evolution
