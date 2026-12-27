import SimplexNode

/-! Unisolvence of the reference lattice and solvability of the actual
square linear system: apply the augmented differential operator in the
monomial basis, then evaluate each row at a lattice point. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n m : ℕ} {p q : Scalar I}

def expansion (c : Index I n → ℝ) (x : Pt I) := ∑ a, c a * mon (powers a) x

theorem poly_expansion (c : Index I n → ℝ) : Poly n (expansion c) :=
  poly_sum univ (p := fun a x => c a * mon (powers a) x)
    (fun a _ => (Poly.term _ (powers_deg a)).scale _)

theorem expand_term (a : Power I) (h : total a ≤ n) : ∃ c : Index I n → ℝ, expansion c = mon a := by
  let b : Index I n :=
    ⟨fun i => ⟨a i,Nat.lt_succ_of_le ((exp_le a i).trans h)⟩,h⟩
  have he : powers b = a := rfl
  refine ⟨fun z => if z = b then 1 else 0, ?_⟩
  funext x
  simp [expansion,he]

theorem expand_poly (hp : Poly n p) : ∃ c : Index I n → ℝ, expansion c = p := by
  induction hp with
  | term a h => exact expand_term _ h
  | add _ _ h₁ h₂ =>
    obtain ⟨c,rfl⟩ := h₁
    obtain ⟨d,rfl⟩ := h₂
    refine ⟨fun a => c a + d a,?_⟩
    funext x; simp only [expansion,add_mul,sum_add_distrib]
  | scale r _ h =>
    obtain ⟨c,rfl⟩ := h
    refine ⟨fun a => r * c a,?_⟩
    funext x; simp only [expansion,mul_assoc,mul_sum]

def vandermonde (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    (Index I n → ℝ) →ₗ[ℝ] (Index I n → ℝ) where
  toFun c a := expansion c (node a)
  map_add' c d := by funext a; simp [expansion,add_mul,sum_add_distrib]
  map_smul' z c := by funext a; simp [expansion,mul_assoc,mul_sum]

theorem vandermonde_bijective (hn : n ≠ 0) : Function.Bijective (vandermonde I n) := by
  have hs : Function.Surjective (vandermonde I n) := by
    intro f
    obtain ⟨c,hc⟩ := expand_poly (poly_interp f)
    refine ⟨c,?_⟩
    funext a; change expansion c (node a) = _
    rw [hc,interp_node hn]
  exact ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩

theorem unisolvent (hn : n ≠ 0) (hp : Poly n p) (hq : Poly n q)
    (he : ∀ a : Index I n, p (node a) = q (node a)) : p = q := by
  obtain ⟨c,rfl⟩ := expand_poly hp
  obtain ⟨d,rfl⟩ := expand_poly hq
  have h : c = d := (vandermonde_bijective (I := I) hn).1 (funext he)
  rw [h]

theorem reconstruct (hn : n ≠ 0) (hp : Poly n p) :
    interp (fun a : Index I n => p (node a)) = p :=
  unisolvent hn (poly_interp _) hp (interp_node hn _)

theorem expansion_injective (hn : n ≠ 0) :
    Function.Injective (expansion (I := I) (n := n)) := by
  intro c d h
  apply (vandermonde_bijective (I := I) hn).1
  funext a; exact congrFun h (node a)

def rows (c : Index I n → ℝ) (a : Index I n) := tri (expansion c) (node a)

theorem rows_bijective (hn : n ≠ 0) : Function.Bijective (rows (I := I) (n := n)) := by
  constructor
  · intro c d he
    apply expansion_injective hn
    apply tri_inj (poly_expansion c) (poly_expansion d)
    exact unisolvent hn (poly_tri (poly_expansion c)) (poly_tri (poly_expansion d)) (congrFun he)
  · intro f
    obtain ⟨q,hq,he⟩ := tri_surj (poly_interp f)
    obtain ⟨c,rfl⟩ := expand_poly hq
    exact ⟨c,funext fun a => (congrFun he _).trans (interp_node hn f a)⟩

theorem rows_solution (hn : n ≠ 0) (hp : Poly n p) (c : Index I n → ℝ)
    (he : ∀ a, rows c a = p (node a)) : expansion c = potential p := by
  symm
  exact potential_eq (poly_expansion c) (unisolvent hn (poly_tri (poly_expansion c)) hp he)

theorem rows_result (hn : n ≠ 0) (p : Scalar I) :
    ∃! c, ∀ a : Index I n, rows c a = p (node a) := by
  obtain ⟨c,he⟩ := (rows_bijective (I := I) hn).2 (fun a => p (node a))
  exact ⟨c,congrFun he,fun _ hd => (rows_bijective hn).1 ((funext hd).trans he.symm)⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.poly_expansion
#print axioms Kasumi.Simplex.expand_term
#print axioms Kasumi.Simplex.expand_poly
#print axioms Kasumi.Simplex.vandermonde_bijective
#print axioms Kasumi.Simplex.unisolvent
#print axioms Kasumi.Simplex.reconstruct
#print axioms Kasumi.Simplex.expansion_injective
#print axioms Kasumi.Simplex.rows_bijective
#print axioms Kasumi.Simplex.rows_solution
#print axioms Kasumi.Simplex.rows_result
