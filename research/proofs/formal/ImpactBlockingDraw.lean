import ImpactBlockingLeaveOne

/-! Integer multiplicities define independent draws with replacement. Tuple
weights count exact elementary outcomes. The held-out position can be chosen
after symmetrizing because the product weights are permutation invariant. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

variable {ι : Type*} {d : Data ι} {m : ℕ}

def weight (p : ι → ℕ) (f : Fin m → ι) : ℕ := ∏ j, p (f j)

theorem cons_weight (p : ι → ℕ) (i : ι) (f : Fin m → ι) :
    weight p (Fin.cons i f) = p i * weight p f := by
  rw [weight,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,weight]

theorem perm_weight (p : ι → ℕ) (f : Fin m → ι) (e : Equiv.Perm (Fin m)) :
    weight p (f ∘ e) = weight p f := Equiv.prod_comp e (fun j => p (f j))

variable [Fintype ι]

def total (p : ι → ℕ) : ℕ := ∑ i, p i

def violations (d : Data ι) (p : ι → ℕ) (f : Fin m → ι) : ℕ :=
  ∑ i, if changes d f i then p i else 0

def position (d : Data ι) (p : ι → ℕ) (j : Fin (m+1)) : ℕ :=
  ∑ f : Fin (m+1) → ι, if critical d f j then weight p f else 0

theorem sum_cons (F : (Fin (m+1) → ι) → ℕ) :
    (∑ f, F f) = ∑ i, ∑ f : Fin m → ι, F (Fin.cons i f) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ι)).sum_comp F,Fintype.sum_prod_type]
  rfl

theorem sum_weight (p : ι → ℕ) (m : ℕ) :
    (∑ f : Fin m → ι, weight p f) = (total p)^m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [sum_cons]
    simp only [cons_weight,← Finset.mul_sum,ih,← Finset.sum_mul]
    rw [pow_succ']
    rfl

theorem first_total (d : Data ι) (p : ι → ℕ) :
    position d p (0 : Fin (m+1)) =
      ∑ f : Fin m → ι, weight p f * violations d p f := by
  rw [position,sum_cons,Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [violations,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [first,cons_weight]
  split <;> simp [mul_comm]

theorem symmetry [NeZero m] (d : Data ι) (p : ι → ℕ) (j : Fin (m+1)) :
    position d p j = position d p (0 : Fin (m+1)) := by
  let e := Equiv.swap (0 : Fin (m+1)) j
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl ι)) _ _ ?_
  intro f
  have he : (e.symm.arrowCongr (Equiv.refl ι)) f = f ∘ e := by rfl
  rw [he,perm d f e 0,perm_weight p f e,show e 0 = j by exact Equiv.swap_apply_left _ _]

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.cons_weight
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.perm_weight
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.sum_cons
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.sum_weight
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.first_total
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.symmetry
