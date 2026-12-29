import ImpactDegreeRadical

/-! A step doubles the degree exactly when its generator is new. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

def combine (hx : x^2 ∈ K) : (K × K) →ₗ[ℚ] step K x hx where
  toFun y := ⟨y.1.val + y.2.val*x,_,y.1.property,_,y.2.property,rfl⟩
  map_add' y z := by
    apply Subtype.ext
    change ((y.1+z.1:K):ℝ) + ((y.2+z.2:K):ℝ)*x =
      (y.1.val+y.2.val*x)+(z.1.val+z.2.val*x)
    rw [IntermediateField.coe_add,IntermediateField.coe_add]
    ring
  map_smul' a y := by
    apply Subtype.ext
    change ((a • y.1:K):ℝ) + ((a • y.2:K):ℝ)*x = a • (y.1.val+y.2.val*x)
    rw [coe_smul,coe_smul,smul_add,smul_mul_assoc]

theorem onto (hx : x^2 ∈ K) : Function.Surjective (combine hx) := by
  rintro ⟨_,a,ha,b,hb,rfl⟩
  exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩

theorem unique (hx : x^2 ∈ K) (hn : x ∉ K) : Function.Injective (combine hx) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have e : a.val+b.val*x = c.val+d.val*x := congrArg Subtype.val h
  have hb : b.val = d.val := by
    by_contra hne
    exact hn (recover (a := a.val) (b := b.val-d.val)
      (by rw [show a.val + (b.val-d.val)*x = c.val by linarith];exact c.property)
      a.property (K.sub_mem b.property d.property) (sub_ne_zero.mpr hne))
  rw [hb] at e
  exact Prod.ext (Subtype.ext (add_right_cancel e)) (Subtype.ext hb)

theorem finite_step [FiniteDimensional ℚ K] (hx : x^2 ∈ K) :
    FiniteDimensional ℚ (step K x hx) := Module.Finite.of_surjective (combine hx) (onto hx)

theorem twice [FiniteDimensional ℚ K] (hx : x^2 ∈ K) (hn : x ∉ K) :
    finrank ℚ (step K x hx) = 2 * finrank ℚ K := by
  rw [← (LinearEquiv.ofBijective (combine hx) ⟨unique hx hn,onto hx⟩).finrank_eq,
    Module.finrank_prod,two_mul]

theorem at_most [FiniteDimensional ℚ K] (hx : x^2 ∈ K) :
    finrank ℚ (step K x hx) ≤ 2 * finrank ℚ K := by
  by_cases h : x ∈ K
  · rw [le_antisymm (step_le hx le_rfl h) (incl hx)]
    omega
  exact (twice hx h).le

theorem integral [FiniteDimensional ℚ K] (hy : y ∈ K) : IsIntegral ℚ y :=
  IntermediateField.isIntegral_iff.mp (IsIntegral.of_finite ℚ (⟨y,hy⟩ : K))

def degree (y : ℝ) := (minpoly ℚ y).natDegree

theorem degree_le [FiniteDimensional ℚ K] (hy : y ∈ K) : degree y ≤ finrank ℚ K := by
  rw [degree,← adjoin.finrank (integral hy)]
  let f := IntermediateField.inclusion (adjoin_simple_le_iff.mpr hy)
  exact LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective

theorem degree_eq [FiniteDimensional ℚ K] (hy : y ∈ K)
    (h : ∀ L : FieldQ, y ∈ L → K ≤ L) : degree y = finrank ℚ K := by
  have he : ℚ⟮y⟯ = K := le_antisymm (adjoin_simple_le_iff.mpr hy)
    (h _ (mem_adjoin_simple_self ℚ y))
  rw [degree,← adjoin.finrank (integral hy),he]

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.onto
#print axioms Kasumi.Impact.Envelope.Degree.unique
#print axioms Kasumi.Impact.Envelope.Degree.finite_step
#print axioms Kasumi.Impact.Envelope.Degree.twice
#print axioms Kasumi.Impact.Envelope.Degree.at_most
#print axioms Kasumi.Impact.Envelope.Degree.integral
#print axioms Kasumi.Impact.Envelope.Degree.degree_le
#print axioms Kasumi.Impact.Envelope.Degree.degree_eq
