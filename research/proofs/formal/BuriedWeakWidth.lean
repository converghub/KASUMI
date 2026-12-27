import BuriedWeakAdversary

/-! Even if the decision tree can spend its total bit budget unequally across sites, a balanced static allocation gives a lower bound on the maximal diameter along the sum direction. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
variable {m n : ℕ} (a : Range) (d : Fin m → ℕ)

def balanced (n : ℕ) := ∀ k, d k = n ∨ d k = n+1

def sumWidth (a : Range) (d : Fin m → ℕ) := ∑ k, (a.hi-a.lo)/(2:ℝ)^d k

theorem one_width (hd : balanced d n) (k : Fin m) :
    (a.hi-a.lo)/(2:ℝ)^d k =
      ((n:ℝ)+2-d k)*(2*resolution (n+1) a.lo a.hi) := by
  rcases hd k with he|he <;> rw [he] <;>
    simp only [resolution,pow_succ,Nat.cast_add,Nat.cast_one] <;> field_simp <;> ring

theorem span_lower (hd : balanced d n)
    (l u : GridPoint (n+1) m)
    (hw : (∑ k, (l k).val)+m*(n+1+1) ≤ (∑ k, (u k).val)+(∑ k, d k)) :
    sumWidth a d ≤ ∑ k, (assigned a u k - assigned a l k) := by
  have hg : (∑ k, ((l k).val : ℝ))+(m:ℝ)*(n+1+1 : ℝ) ≤
      (∑ k, ((u k).val : ℝ))+(∑ k, (d k : ℝ)) := by exact_mod_cast hw
  have hk (k : Fin m) : assigned a u k-assigned a l k =
      ((u k).val - ((l k).val : ℝ)) * (2*resolution (n+1) a.lo a.hi) := by
    unfold assigned packPoint
    ring
  simp only [sumWidth,one_width a d hd,hk,←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (resolution_nonnegative _ _))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  linarith

theorem same_but_apart {f : Profile m → Prediction} (hf : LocalBits (∑ k, d k) f)
    (hd : balanced d n) :
    ∃ p q : Profile m, (∀ k, Admits a (p k)) ∧ (∀ k, Admits a (q k)) ∧ f p = f q ∧
      sumWidth a d ≤ ∑ k, (q k-p k) := by
  obtain ⟨l,u,he,hw⟩ := adversarial_pair a hf (n+1)
  exact ⟨assigned a l,assigned a u,fun _ => pack_inside _ _ _,
    fun _ => pack_inside _ _ _,he,span_lower a d hd l u hw⟩

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.one_width
#print axioms Kasumi.BuriedWeak.span_lower
#print axioms Kasumi.BuriedWeak.same_but_apart
