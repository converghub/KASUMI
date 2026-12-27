import SimplexInterface

/-! Assembling with exterior faces only. The permutation sends an
interior cell-face occurrence to its mate and fixes every exterior
occurrence. Consistency follows for every pair of conforming P2 fields. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {k m a : ℕ}

abbrev Occurrence (C I : Type) := C × Side I
abbrev Pairs (C I : Type) := Equiv.Perm (Occurrence C I)

def exterior (π : Pairs C I) (t : Occurrence C I → ℝ) (z : Occurrence C I) :=
  if π z = z then t z else 0

def faceTerm (R : Rule I m) (v : C → Field I) (p q : C → Scalar I) (z : Occurrence C I) :=
  rate R (carry (v z.1) (fun x => p z.1 x * q z.1 x)) z.2

def conforming (π : Pairs C I) (v : C → Field I) (p q : C → Scalar I) :=
  ∀ z, π z ≠ z → ∃ e : Labels I, e z.2 = (π z).2 ∧
    Opposite e z.2 (v z.1) (v (π z).1) ∧ SharedTrace e z.2 (p z.1) (p (π z).1) ∧
    SharedTrace e z.2 (q z.1) (q (π z).1)

def domainAdvect (V : Volume I a) (v : C → Field I) (p q : C → Scalar I) :=
  ∑ c, integrate V (fun x => p c x * advect (v c) (q c) x)

def domainSkew (V : Volume I a) (R : Rule I m) (π : Pairs C I)
    (v : C → Field I) (p q : C → Scalar I) :=
  (domainAdvect V v p q - domainAdvect V v q p +
    ∑ z, exterior π (faceTerm R v p q) z) / 2

theorem sum_exterior (π : Pairs C I) (t : Occurrence C I → ℝ)
    (h : ∀ z, π z ≠ z → t z + t (π z) = 0) :
    ∑ z, exterior π t z = ∑ z, t z := by
  have he (z : Occurrence C I) : 2 * exterior π t z = t z + t (π z) := by
    by_cases hπ : π z = z
    · rw [exterior,if_pos hπ,two_mul,hπ]
    · rw [exterior,if_neg hπ,h _ hπ,mul_zero]
  have hs := sum_congr (s₁ := univ) rfl (fun z _ => he z)
  rw [← mul_sum,sum_add_distrib,Equiv.sum_comp π t,two_mul] at hs
  linarith

omit [DecidableEq I] [DecidableEq C] in
theorem sum_faceTerm (R : Rule I m) (v : C → Field I) (p q : C → Scalar I) :
    ∑ z, faceTerm R v p q z = ∑ c, flowTest R (v c) (fun x => p c x * q c x) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun c _ => Fintype.sum_option _

variable {π : Pairs C I} {v : C → Field I} {p q : C → Scalar I}

theorem external_test [Nonempty I] (R : Rule I m) (S : Rule I k)
    (hm : Fintype.card I+5 ≤ m) (hk : Fintype.card I+6 ≤ k)
    (hv : ∀ c i, Poly (Fintype.card I+1) (v c i)) (hp : ∀ c, Poly 2 (p c))
    (hq : ∀ c, Poly 2 (q c)) (hc : conforming π v p q) :
    ∑ z, exterior π (faceTerm R v p q) z =
      ∑ c, flowTest R (v c) (fun x => p c x * q c x) := by
  rw [← sum_faceTerm]
  apply sum_exterior
  intro z hz
  obtain ⟨e,he,ht,htp,htq⟩ := hc z hz
  unfold faceTerm
  rw [← he]
  exact opposite_boundary R S hm hk (hv _) ht htp htq (hp _) (hq _)

theorem assembled_consistency [Nonempty I] (V : Volume I a) (R : Rule I m) (S : Rule I k)
    (ha : Fintype.card I+4 ≤ a) (hm : Fintype.card I+5 ≤ m) (hk : Fintype.card I+6 ≤ k)
    (hv : ∀ c i, Poly (Fintype.card I+1) (v c i)) (hp : ∀ c, Poly 2 (p c))
    (hq : ∀ c, Poly 2 (q c)) (hc : conforming π v p q) (hz : ∀ c, divergence (v c) = fun _ => 0) :
    domainSkew V R π v p q = domainAdvect V v p q := by
  rw [domainSkew,external_test R S hm hk hv hp hq hc]
  unfold domainAdvect
  rw [← sum_sub_distrib,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [← div_eq_mul_inv]
  exact consistent_skew V R (hv c) (hp c) (hq c) (hz c) ha hm

theorem assembled_energy (V : Volume I a) (R : Rule I m) (π : Pairs C I)
    (v : C → Field I) (p : C → Scalar I) :
    domainSkew V R π v p p = (∑ z, exterior π (faceTerm R v p p) z) / 2 := by
  rw [domainSkew,sub_self,zero_add]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.sum_exterior
#print axioms Kasumi.Simplex.sum_faceTerm
#print axioms Kasumi.Simplex.external_test
#print axioms Kasumi.Simplex.assembled_consistency
#print axioms Kasumi.Simplex.assembled_energy
