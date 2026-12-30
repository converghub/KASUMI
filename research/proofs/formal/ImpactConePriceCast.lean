import ImpactConePriceLevel

/-! The same charges, observation prices and membership questions survive extension from ℚ to K. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → ℚ} {y r w : I → ℚ} {u d x z : J → ℚ} {t B : ℚ}


omit [Fintype I] [Fintype J] [LinearOrder K] [IsStrictOrderedRing K] in
theorem cast_face {A : J → I → ℚ} :
    face (liftM K A) (liftV K u) = liftM K (face A u) := by
  funext j k
  cases k <;> simp only [face,liftM,liftV,Rat.cast_neg]

omit [Fintype I] [LinearOrder K] [IsStrictOrderedRing K] in
theorem cast_level {b : I → ℚ} :
    level (liftV K b) (t:K) = liftV K (level b t) := by
  funext k
  cases k <;> simp only [level,liftV,Rat.cast_neg]

omit [Fintype I] [Fintype J] [LinearOrder K] [IsStrictOrderedRing K] in
theorem cast_stack :
    stack (liftM K lo) (liftM K hi) = liftM K (stack lo hi) := by
  funext j k
  simp only [stack,liftM,liftV,apply_ite ((↑) : ℚ → K),Rat.cast_neg]

omit [Fintype I] in
theorem cast_rhs :
    rhs (liftV K y) (liftV K r) = liftV K (rhs y r) := by
  funext k
  simp only [rhs,liftV,apply_ite ((↑) : ℚ → K),Rat.cast_add,Rat.cast_sub]

omit [Fintype J] in
theorem cast_cost (j : J) : cost (liftM K lo) (liftM K hi) (liftV K w) j =
    ↑(cost lo hi w j) := by
  simp only [cost,liftM,liftV,Rat.cast_sum,Rat.cast_min,Rat.cast_mul]

theorem cast_cap :
    cap (liftV K y) (liftV K r) (liftV K w) = ↑(cap y r w) := by
  simp only [cap,liftV,Rat.cast_sum,Rat.cast_abs,Rat.cast_add,Rat.cast_mul]

theorem cast_values (hd : ∀ j, 0 ≤ d j) :
    (t:K) ∈ Values (liftM K lo) (liftM K hi) (liftV K y) (liftV K r) (liftV K d) (liftV K u) ↔
      t ∈ Values lo hi y r d u := by
  have hu : -liftV K u = liftV K (-u) := by
    funext j
    simp only [liftV,Pi.neg_apply,Rat.cast_neg]
  rw [at_level,at_level,cast_stack,cast_rhs,hu,cast_face,cast_face,cast_level,←Rat.cast_neg,
    cast_level,cast_fits hd]

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.cast_face
#print axioms Kasumi.Impact.Cone.Price.cast_level
#print axioms Kasumi.Impact.Cone.Price.cast_stack
#print axioms Kasumi.Impact.Cone.Price.cast_rhs
#print axioms Kasumi.Impact.Cone.Price.cast_cost
#print axioms Kasumi.Impact.Cone.Price.cast_cap
#print axioms Kasumi.Impact.Cone.Price.cast_values
