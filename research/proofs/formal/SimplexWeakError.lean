import SimplexMass
import SimplexDomain
import SimplexControls

/-! Assemble the mass-norm estimate even if conformity is in doubt.
Missing interior contributions are an explicit signed term. With
matching interfaces they cancel, leaving only the divergence defect. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {a m k : ℕ}

variable {π : Pairs C I} {v : C → Field I} {Z p q : C → Scalar I}
  {V : Volume I a} {R : Rule I m} {T : ℝ}

def domainMass (V : Volume I a) (Z p : C → Scalar I) := ∑ i, mass V (Z i) (p i)

def missingFlux (R : Rule I m) (π : Pairs C I) (v : C → Field I) (p q : C → Scalar I) :=
  ∑ z, (faceTerm R v p q z - exterior π (faceTerm R v p q) z)

theorem jump_identity [Nonempty I] (V : Volume I a) (R : Rule I m) (π : Pairs C I)
    (hv : ∀ i j, Poly (Fintype.card I+1) (v i j)) (hp : ∀ i, Poly 2 (p i)) (hq : ∀ i, Poly 2 (q i))
    (ha : Fintype.card I+4 ≤ a) (hm : Fintype.card I+5 ≤ m) :
    2 * (domainSkew V R π v p q - domainAdvect V v p q) + missingFlux R π v p q =
      ∑ i, defect V (v i) (p i) (q i) := by
  have hj := sum_congr (s₁ := univ) rfl
    (fun i _ => skew_defect V R (hv i) (hp i) (hq i) ha hm)
  rw [← hj,missingFlux,sum_sub_distrib,sum_faceTerm,domainSkew]
  unfold domainAdvect skew
  simp only [div_eq_mul_inv,← mul_sum,← sum_mul,sum_sub_distrib,sum_add_distrib]
  ring

theorem missing_zero [Nonempty I] (R : Rule I m) (S : Rule I k)
    (hm : Fintype.card I+5 ≤ m) (hk : Fintype.card I+6 ≤ k)
    (hv : ∀ i j, Poly (Fintype.card I+1) (v i j)) (hp : ∀ i, Poly 2 (p i)) (hq : ∀ i, Poly 2 (q i))
    (hc : conforming π v p q) : missingFlux R π v p q = 0 := by
  rw [missingFlux,sum_sub_distrib,sum_faceTerm,external_test R S hm hk hv hp hq hc,sub_self]

omit [DecidableEq C] in
theorem domain_mass (hV : PositiveVolume V)
    (hd : ∀ i x, Inside x → |divergence (v i) x| ≤ T * Z i x) (p q : C → Scalar I) :
    (∑ i, defect V (v i) (p i) (q i))^2 ≤ T^2 * domainMass V Z p * domainMass V Z q := by
  have h (s t : ℝ) : 0 ≤ s^2 * (T*domainMass V Z p) +
      (2*s*t) * (∑ i, defect V (v i) (p i) (q i)) + t^2 * (T*domainMass V Z q) := by
    simp only [domainMass,mul_sum,← sum_add_distrib]
    exact sum_nonneg fun i _ => mass_positive_form hV (hd i) (p i) (q i) s t
  exact (two_by_two h).trans_eq (by ring)

theorem jump_bound [Nonempty I] (hV : PositiveVolume V) (R : Rule I m) (π : Pairs C I)
    (hv : ∀ i j, Poly (Fintype.card I+1) (v i j)) (hp : ∀ i, Poly 2 (p i)) (hq : ∀ i, Poly 2 (q i))
    (ha : Fintype.card I+4 ≤ a) (hm : Fintype.card I+5 ≤ m)
    (hd : ∀ i x, Inside x → |divergence (v i) x| ≤ T * Z i x) :
    (2 * (domainSkew V R π v p q - domainAdvect V v p q) + missingFlux R π v p q)^2 ≤
      T^2 * domainMass V Z p * domainMass V Z q := by
  rw [jump_identity V R π hv hp hq ha hm]
  exact domain_mass hV hd p q

theorem domain_mass_bound [Nonempty I] (hV : PositiveVolume V) (R : Rule I m) (S : Rule I k)
    (hv : ∀ i j, Poly (Fintype.card I+1) (v i j)) (hp : ∀ i, Poly 2 (p i)) (hq : ∀ i, Poly 2 (q i))
    (ha : Fintype.card I+4 ≤ a) (hm : Fintype.card I+5 ≤ m) (hk : Fintype.card I+6 ≤ k)
    (hc : conforming π v p q) (hd : ∀ i x, Inside x → |divergence (v i) x| ≤ T * Z i x) :
    (2 * (domainSkew V R π v p q - domainAdvect V v p q))^2 ≤
      T^2 * domainMass V Z p * domainMass V Z q := by
  have h := jump_bound hV R π hv hp hq ha hm hd
  rwa [missing_zero R S hm hk hv hp hq hc,add_zero] at h

end Kasumi.Simplex

#print axioms Kasumi.Simplex.jump_identity
#print axioms Kasumi.Simplex.missing_zero
#print axioms Kasumi.Simplex.domain_mass
#print axioms Kasumi.Simplex.jump_bound
#print axioms Kasumi.Simplex.domain_mass_bound
