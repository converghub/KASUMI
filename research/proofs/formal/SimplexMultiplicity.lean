import SimplexBackflow

/-! Permutations preserving a word consist of one independent
permutation for each fiber. This identifies the integer orbit factor
with the product of the factorials used in a face monomial integral. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {A B : Type}

abbrev Stabilizes (w : A → B) := {σ : Equiv.Perm A // rearrange w σ = w}
abbrev Within (w : A → B) := ∀ b, Equiv.Perm {i // w i = b}

variable {w : A → B}

theorem keeps_value (σ : Stabilizes w) (a : A) : w (σ.val a) = w a :=
  congrFun σ.property a

theorem keeps_value_inv (σ : Stabilizes w) (a : A) : w (σ.val.symm a) = w a := by
  rw [← keeps_value σ (σ.val.symm a),Equiv.apply_symm_apply]

def separate (σ : Stabilizes w) : Within w :=
  fun _ => {
    toFun := fun x => ⟨σ.val x.val,(keeps_value σ _).trans x.property⟩
    invFun := fun x => ⟨σ.val.symm x.val,(keeps_value_inv σ _).trans x.property⟩
    left_inv := fun _ => Subtype.ext (Equiv.symm_apply_apply σ.val _)
    right_inv := fun _ => Subtype.ext (Equiv.apply_symm_apply σ.val _)
  }

def induced (τ : Within w) (a : A) : A := (τ (w a) ⟨a,rfl⟩).val

theorem induced_value (τ : Within w) (b : B) (a : A) (h : w a = b) :
    induced τ a = (τ b ⟨a,h⟩).val := by subst b; rfl

theorem induced_inverse (τ : Within w) (a : A) :
    induced (fun b => (τ b).symm) (induced τ a) = a := by
  have h : w (induced τ a) = w a := (τ (w a) ⟨a,rfl⟩).property
  rw [induced_value _ (w a) _ h]
  exact congrArg Subtype.val ((τ (w a)).symm_apply_apply ⟨a,rfl⟩)

def together (τ : Within w) : Stabilizes w :=
  ⟨⟨induced τ,induced (fun b => (τ b).symm),induced_inverse τ,
    induced_inverse (fun b => (τ b).symm)⟩,funext fun a => (τ (w a) ⟨a,rfl⟩).property⟩

def stabilizeEquiv (w : A → B) : Stabilizes w ≃ Within w where
  toFun := separate
  invFun := together
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv τ := funext fun b =>
    Equiv.ext fun a => Subtype.ext (induced_value τ b a.val a.property)

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem stabilizer_size (w : A → B) :
    (univ.filter (fun σ => rearrange w σ = w)).card =
      ∏ b, Nat.factorial (univ.filter (fun a => w a = b)).card := by
  have he := Fintype.card_congr (stabilizeEquiv w)
  unfold Stabilizes Within at he
  simpa only [Fintype.card_subtype,Fintype.card_pi,Fintype.card_perm] using he

theorem orbit_factorial (w : A → B) :
    (orbitWords w).card * (∏ b, Nat.factorial (univ.filter (fun a => w a = b)).card) =
      Nat.factorial (Fintype.card A) := by
  have he := card_eq_sum_card_image (rearrange w) univ
  rw [card_univ,Fintype.card_perm] at he
  rw [← stabilizer_size,he,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hv => (fiber_card hv).symm

theorem multiplicity_factorial (w : A → B) :
    multiplicity w = ∏ b, Nat.factorial (univ.filter (fun a => w a = b)).card := by
  apply Nat.eq_of_mul_eq_mul_left (orbit_positive w)
  rw [orbit_factorial,mul_comm,multiplicity_exact]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.keeps_value
#print axioms Kasumi.Simplex.keeps_value_inv
#print axioms Kasumi.Simplex.induced_value
#print axioms Kasumi.Simplex.induced_inverse
#print axioms Kasumi.Simplex.stabilizer_size
#print axioms Kasumi.Simplex.orbit_factorial
#print axioms Kasumi.Simplex.multiplicity_factorial
