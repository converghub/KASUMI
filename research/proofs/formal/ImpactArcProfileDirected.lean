import ImpactArcProfileMeans

/-! Directed fixed-point arithmetic for the logarithm recurrence. The comparison
keeps nonnegativity explicitly, including a zero on the lower grid. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def Covers (up : Bool) (estimate target : ℝ) : Prop :=
  0 ≤ estimate ∧ 0 ≤ target ∧ if up then target ≤ estimate else estimate ≤ target

def divide (up : Bool) (a b : ℤ) := if up then -((-a) / b) else a / b

variable {u : Bool} {p q x y : ℝ}

theorem reflexive (u : Bool) (hx : 0 ≤ x) : Covers u x x :=
  ⟨hx,hx,by simp⟩

theorem chain (h : Covers u x y) (h' : Covers u y p) : Covers u x p := by
  refine ⟨h.1,h'.2.1,?_⟩
  cases u
  · exact le_trans h.2.2 h'.2.2
  · exact le_trans h'.2.2 h.2.2

theorem sum_pair (h : Covers u x y) (h' : Covers u p q) :
    Covers u (x+p) (y+q) := by
  refine ⟨add_nonneg h.1 h'.1,add_nonneg h.2.1 h'.2.1,?_⟩
  cases u
  · exact add_le_add h.2.2 h'.2.2
  · exact add_le_add h.2.2 h'.2.2

theorem positive_product (h : Covers u x y) (h' : Covers u p q) :
    Covers u (x*p) (y*q) := by
  refine ⟨mul_nonneg h.1 h'.1,mul_nonneg h.2.1 h'.2.1,?_⟩
  cases u
  · exact mul_le_mul h.2.2 h'.2.2 h'.1 h.2.1
  · exact mul_le_mul h.2.2 h'.2.2 h'.2.1 h.1

theorem positive_div (h : Covers u x y) (hp : 0 ≤ p) :
    Covers u (x/p) (y/p) := by
  simpa only [div_eq_mul_inv] using
    positive_product h (reflexive u (inv_nonneg.mpr hp))

theorem sum_bounds {a b : ℕ → ℝ} {n : ℕ} (h : ∀ j < n, Covers u (a j) (b j)) :
    Covers u (∑ j ∈ Finset.range n, a j) (∑ j ∈ Finset.range n, b j) := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using
      (reflexive u (le_refl (0:ℝ)))
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact sum_pair (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self n))

theorem quotient {m d : ℤ} (hd : 0 < d) (h : Covers u m x) :
    Covers u (divide u m d) (x/(d:ℝ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine chain ?_ (positive_div h hd'.le)
  have hm : 0 ≤ m := by exact_mod_cast h.1
  cases u
  · have hr : 0 ≤ m/d := Int.ediv_nonneg hm hd.le
    refine ⟨by exact_mod_cast hr,div_nonneg h.1 hd'.le,?_⟩
    change ((m/d:ℤ):ℝ) ≤ m/(d:ℝ)
    apply (le_div_iff₀ hd').mpr
    exact_mod_cast Int.ediv_mul_le m hd.ne'
  · have hr : (m:ℝ)/(d:ℝ) ≤ ((-((-m)/d):ℤ):ℝ) := by
      apply (div_le_iff₀ hd').mpr
      have hl : m ≤ -((-m)/d)*d := by
        rw [neg_mul,le_neg]
        exact Int.ediv_mul_le _ hd.ne'
      exact_mod_cast hl
    exact ⟨(div_nonneg h.1 hd'.le).trans hr,div_nonneg h.1 hd'.le,hr⟩

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reflexive
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.chain
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.sum_pair
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.positive_product
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.positive_div
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.sum_bounds
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.quotient
