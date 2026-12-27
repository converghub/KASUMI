import SimplexCorner
import Mathlib.Data.Fintype.Perm

/-! Grouping identical monomials by their distinct column permutations.
The multiplicity factor d! / group size is an exact natural number. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {B : Type} [DecidableEq B]

def rearrange (w : I → B) (σ : Equiv.Perm I) : I → B := fun i => w (σ i)
def orbitWords (w : I → B) := univ.image (rearrange w)
def multiplicity (w : I → B) := Nat.factorial (Fintype.card I) / (orbitWords w).card
def orbitMean (h : (I → B) → ℝ) (w : I → B) :=
  (∑ v ∈ orbitWords w, h v) / ((orbitWords w).card : ℝ)

variable {v w : I → B}

omit [Fintype I] [DecidableEq I] [DecidableEq B] in
theorem rearrange_mul (w : I → B) (σ τ : Equiv.Perm I) :
    rearrange (rearrange w σ) τ = rearrange w (σ*τ) := rfl

omit [Fintype I] [DecidableEq I] [DecidableEq B] in
theorem rearrange_one (w : I → B) : rearrange w 1 = w := rfl

theorem mem_orbit (w : I → B) : w ∈ orbitWords w :=
  mem_image.mpr ⟨1,mem_univ _,rearrange_one w⟩

theorem orbit_positive (w : I → B) : 0 < (orbitWords w).card := card_pos.mpr ⟨w,mem_orbit w⟩

theorem orbit_reverse (h : v ∈ orbitWords w) : w ∈ orbitWords v := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨σ⁻¹,mem_univ _,by rw [rearrange_mul,mul_inv_cancel,rearrange_one]⟩

theorem orbit_subset (h : v ∈ orbitWords w) : orbitWords v ⊆ orbitWords w := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp h
  intro u hu
  obtain ⟨τ,_,rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨σ*τ,mem_univ _,rfl⟩

theorem orbit_same (h : v ∈ orbitWords w) : orbitWords v = orbitWords w :=
  Subset.antisymm (orbit_subset h) (orbit_subset (orbit_reverse h))

theorem orbit_weight {v w : Word I} (h : v ∈ orbitWords w) (x : Pt I) : weight v x = weight w x := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp h
  exact Equiv.prod_comp σ (fun i => bary (w i) x)

theorem fiber_card (h : v ∈ orbitWords w) :
    (univ.filter (fun σ => rearrange w σ = v)).card =
      (univ.filter (fun σ => rearrange w σ = w)).card := by
  obtain ⟨τ,_,rfl⟩ := mem_image.mp h
  refine card_bij' (fun σ _ => σ * τ⁻¹) (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← rearrange_mul,(mem_filter.mp hσ).2,rearrange_mul,mul_inv_cancel,rearrange_one]
  · intro σ hσ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← rearrange_mul,(mem_filter.mp hσ).2]
  · intro σ _; simp
  · intro σ _; simp

theorem orbit_divides (w : I → B) : (orbitWords w).card ∣ Nat.factorial (Fintype.card I) := by
  have h := card_eq_sum_card_image (rearrange w) univ
  rw [card_univ,Fintype.card_perm] at h
  rw [h]
  let s := (univ.filter (fun σ => rearrange w σ = w)).card
  refine ⟨s,?_⟩
  calc
    _ = ∑ _ ∈ orbitWords w, s := sum_congr rfl fun _ hv => fiber_card hv
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem multiplicity_exact (w : I → B) :
    multiplicity w * (orbitWords w).card = Nat.factorial (Fintype.card I) :=
  Nat.div_mul_cancel (orbit_divides _)

theorem multiplicity_real (w : I → B) :
    (multiplicity w : ℝ) * (orbitWords w).card = fact (Fintype.card I) := by
  rw [← Nat.cast_mul,multiplicity_exact,fact]

theorem multiply_orbit (h : (I → B) → ℝ) (w : I → B) :
    fact (Fintype.card I) * orbitMean h w =
      (multiplicity w : ℝ) * ∑ v ∈ orbitWords w, h v := by
  have hn : ((orbitWords w).card : ℝ) ≠ 0 := by exact_mod_cast (orbit_positive w).ne'
  rw [← multiplicity_real w,orbitMean]
  field_simp
  ring

theorem invariant_average [Fintype B] (h a : (I → B) → ℝ)
    (ha : ∀ {u w}, u ∈ orbitWords w → a u = a w) :
    ∑ w, a w * orbitMean h w = ∑ w, a w * h w := by
  let term (w v : I → B) := a w * h v / ((orbitWords w).card : ℝ)
  have hs (w : I → B) : a w * orbitMean h w = ∑ v, if v ∈ orbitWords w then term w v else 0 := by
    rw [Fintype.sum_extend_by_zero]
    simp only [term,orbitMean,div_eq_mul_inv,← sum_mul,← mul_sum,mul_assoc]
  have ht (w v : I → B) : (if v ∈ orbitWords w then term w v else 0) =
      (if w ∈ orbitWords v then term v v else 0) := by
    by_cases hm : v ∈ orbitWords w
    · rw [if_pos hm,if_pos (orbit_reverse hm)]
      unfold term
      rw [orbit_same hm,ha hm]
    · rw [if_neg hm,if_neg (fun ht => hm (orbit_reverse ht))]
  simp only [hs]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  trans ∑ w, if w ∈ orbitWords v then term v v else 0
  · exact sum_congr rfl fun w _ => ht w v
  rw [Fintype.sum_extend_by_zero _ (fun _ => term v v),sum_const,nsmul_eq_mul]
  have hn : ((orbitWords v).card : ℝ) ≠ 0 := by exact_mod_cast (orbit_positive v).ne'
  exact mul_div_cancel₀ _ hn

theorem orbit_average (h : Word I → ℝ) (x : Pt I) :
    ∑ w, weight w x * orbitMean h w = ∑ w, weight w x * h w :=
  invariant_average h (fun w => weight w x) (fun hv => orbit_weight hv x)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.rearrange_mul
#print axioms Kasumi.Simplex.rearrange_one
#print axioms Kasumi.Simplex.mem_orbit
#print axioms Kasumi.Simplex.orbit_positive
#print axioms Kasumi.Simplex.orbit_reverse
#print axioms Kasumi.Simplex.orbit_subset
#print axioms Kasumi.Simplex.orbit_same
#print axioms Kasumi.Simplex.orbit_weight
#print axioms Kasumi.Simplex.fiber_card
#print axioms Kasumi.Simplex.orbit_divides
#print axioms Kasumi.Simplex.multiplicity_exact
#print axioms Kasumi.Simplex.multiplicity_real
#print axioms Kasumi.Simplex.multiply_orbit
#print axioms Kasumi.Simplex.invariant_average
#print axioms Kasumi.Simplex.orbit_average
