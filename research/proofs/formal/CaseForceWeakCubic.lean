import CaseForceWeakMoments

/-! Converting the integer table to the continuous cubic integral. -/
noncomputable section
namespace Kasumi.CaseForce.Patch
open intervalIntegral

def bary (i : Fin 3) (x y : ℝ) : ℝ := if i=0 then 1-x-y else if i=1 then x else y

def count (a i j k : Fin 3) : ℕ :=
  (if i=a then 1 else 0)+(if j=a then 1 else 0)+(if k=a then 1 else 0)

theorem exponent_sum : ∀ i j k, count 0 i j k + count 1 i j k + count 2 i j k = 3 := by
  decide +kernel

theorem repeated : ∀ i j k, multiplicity i j k =
    ((count 0 i j k).factorial * (count 1 i j k).factorial * (count 2 i j k).factorial : ℕ) := by
  decide +kernel

theorem bary_exp (i : Fin 3) (x y : ℝ) :
    bary i x y = (1-x-y)^(if i=0 then 1 else 0 : ℕ) *
      y^(if i=2 then 1 else 0 : ℕ) * x^(if i=1 then 1 else 0 : ℕ) := by
  fin_cases i <;> simp +decide [bary]

theorem cubic_monomial (i j k : Fin 3) (x y : ℝ) :
    bary i x y * bary j x y * bary k x y =
      (1-x-y)^count 0 i j k * y^count 2 i j k * x^count 1 i j k := by
  rw [bary_exp,bary_exp,bary_exp]
  simp only [count,pow_add]
  ring

theorem cubic_moment (i j k : Fin 3) :
    120 * (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x),
      bary i x y * bary j x y * bary k x y) = (multiplicity i j k:ℝ) := by
  simp_rw [cubic_monomial]
  rw [baryMoment,exponent_sum, repeated]
  norm_num [Nat.factorial]
  ring

theorem cubic_inner (i j k : Fin 3) (x : ℝ) :
    Continuous (fun y => bary i x y * bary j x y * bary k x y) := by
  simp_rw [cubic_monomial]
  fun_prop

theorem cubic_outer (i j k : Fin 3) :
    Continuous (fun x => ∫ y in (0:ℝ)..(1-x),
      bary i x y * bary j x y * bary k x y) := by
  simp_rw [cubic_monomial,integral_mul_const,betaSegment]
  fun_prop

/-- Finite sums on the actual reference triangle. The inner and outer
continuity checks allow the interval integrals to be commuted with the sum. -/
theorem triangle_sum {I : Type*} [Fintype I] (f : I → ℝ → ℝ → ℝ)
    (h : ∀ i x, Continuous (f i x))
    (g : ∀ i, Continuous (fun x => ∫ y in (0:ℝ)..(1-x), f i x y)) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), ∑ i, f i x y) =
      ∑ i, ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), f i x y := by
  rw [←integral_finset_sum (f:=fun i x => ∫ y in (0:ℝ)..(1-x), f i x y)
    (fun i _ => (g i).intervalIntegrable _ _)]
  apply integral_congr
  intro x _
  exact integral_finset_sum (f:=fun i => f i x) (fun i _ => (h i x).intervalIntegrable _ _)

def cubicForm (c : Fin 3 → Fin 3 → Fin 3 → ℤ) (x y : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, (c i j k:ℝ) * bary i x y * bary j x y * bary k x y

theorem integral_cubic (c : Fin 3 → Fin 3 → Fin 3 → ℤ) :
    120 * (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), cubicForm c x y) =
      ∑ i, ∑ j, ∑ k, (multiplicity i j k:ℝ) * (c i j k:ℝ) := by
  let f := fun (p : Fin 3 × Fin 3 × Fin 3) (x y : ℝ) =>
    (c p.1 p.2.1 p.2.2:ℝ) * (bary p.1 x y * bary p.2.1 x y * bary p.2.2 x y)
  have e (x y : ℝ) : cubicForm c x y = ∑ p, f p x y := by
    simp only [Fintype.sum_prod_type,cubicForm,f,mul_assoc]
  have h (p : Fin 3 × Fin 3 × Fin 3) (x : ℝ) : Continuous (f p x) :=
    continuous_const.mul (cubic_inner _ _ _ _)
  have g (p : Fin 3 × Fin 3 × Fin 3) :
      Continuous (fun x => ∫ y in (0:ℝ)..(1-x), f p x y) := by
    simp_rw [f,integral_const_mul]
    exact continuous_const.mul (cubic_outer _ _ _)
  simp_rw [e]
  rw [triangle_sum f h g]
  simp only [Fintype.sum_prod_type,f,integral_const_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [←cubic_moment]
  ring

theorem load_cubic (t : Tri) (r : Fin 3) :
    (load t r:ℝ) = 480 * (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x),
      (1/4:ℝ) * cubicForm (coeff t r) x y) := by
  rw [cubic_expansion]
  simp only [Int.cast_sum,Int.cast_mul,integral_const_mul]
  rw [←integral_cubic]
  ring

end Kasumi.CaseForce.Patch
#print axioms Kasumi.CaseForce.Patch.exponent_sum
#print axioms Kasumi.CaseForce.Patch.repeated
#print axioms Kasumi.CaseForce.Patch.bary_exp
#print axioms Kasumi.CaseForce.Patch.cubic_monomial
#print axioms Kasumi.CaseForce.Patch.cubic_moment
#print axioms Kasumi.CaseForce.Patch.cubic_inner
#print axioms Kasumi.CaseForce.Patch.cubic_outer
#print axioms Kasumi.CaseForce.Patch.triangle_sum
#print axioms Kasumi.CaseForce.Patch.integral_cubic
#print axioms Kasumi.CaseForce.Patch.load_cubic
