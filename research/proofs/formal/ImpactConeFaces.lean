import ImpactConeAlternative

/-! Homogeneous lifting of strict signs. Any positive pattern is represented exactly. No numerical tolerance is used, also when the feasible set has empty interior. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]


def Pattern (d x : I → K) := ∀ i, 0 ≤ x i ∧ (0 < d i → 0 < x i)

variable {d x : I → K}

theorem rescale (hx : Pattern d x) :
    ∃ t : K, 0 ≤ t ∧ ∀ i, d i ≤ (1+t)*x i := by
  classical
  let κ := fun i => max 0 (d i / x i)
  let t := ∑ i, κ i
  have ht : 0 ≤ t := sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨t,ht,fun i => ?_⟩
  rcases le_or_gt (d i) 0 with h|h
  · exact h.trans (mul_nonneg (by positivity) (hx i).1)
  have hu := (hx i).2 h
  apply (div_le_iff₀ hu).mp
  have hk : κ i ≤ t := single_le_sum (f:=κ) (fun _ _ => le_max_left _ _) (mem_univ i)
  exact (le_max_right _ _).trans (hk.trans (le_add_of_nonneg_left zero_le_one))

omit [Fintype I] in
theorem from_scaled {t : K} (ht : 0 ≤ t) (hd : ∀ i, 0 ≤ d i) (hv : ∀ i, 0 ≤ x i) :
    Pattern d (fun i => (x i+d i)/(1+t)) := by
  have h : 0 < 1+t := by positivity
  exact fun i => ⟨div_nonneg (add_nonneg (hv i) (hd i)) h.le,
    fun hi => div_pos (add_pos_of_nonneg_of_pos (hv i) hi) h⟩

variable [Fintype J]

def homogenize (A : J → I → K) (b : I → K) : Option J → I → K
  | none => fun i => -b i
  | some j => A j

def shift (A : J → I → K) (b : I → K) (d : J → K) (i : I) := b i-act univ A d i

def Fits (A : J → I → K) (b : I → K) (d : J → K) :=
  ∃ x, Pattern d x ∧ ∀ i, act univ A x i ≤ b i

omit [Fintype I] [LinearOrder K] [IsStrictOrderedRing K] in
theorem at_option {A : J → I → K} {b : I → K} (u : Option J → K) (i : I) :
    act univ (homogenize A b) u i = -u none*b i+act univ A (fun j => u (some j)) i := by
  simp only [act,Fintype.sum_option,homogenize,mul_neg,neg_mul]

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.rescale
#print axioms Kasumi.Impact.Cone.from_scaled
#print axioms Kasumi.Impact.Cone.at_option
