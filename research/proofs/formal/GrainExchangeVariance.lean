import GrainExchangeProjection

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! Exact local pair variances. There is no division by the total support
load, so an empty cell contributes zero without a special limiting argument. -/

variable {A : Type*} [Fintype A] (μ : A → ℝ)
def scalarVariance (x : A → ℝ) :=
  (∑ i, μ i)*(∑ i, μ i * (x i)^2) - (∑ i, μ i * x i)^2
def vectorVariance (x : A → V) :=
  (∑ i, μ i)*(∑ i, μ i * dot (x i) (x i)) -
    dot (∑ i, μ i • x i) (∑ i, μ i • x i)

theorem variance_pairs (x : A → ℝ) :
    scalarVariance μ x = (∑ i, ∑ j, μ i * μ j * (x i-x j)^2)/2 := by
  have h (i j : A) :
      μ i * μ j * (x i-x j)^2 =
        (μ i * x i^2)*μ j + μ i*(μ j*x j^2) - 2*((μ i*x i)*(μ j*x j)) := by ring
  simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  unfold scalarVariance
  ring

theorem variance_nn (h : ∀ i, 0 ≤ μ i) (x : A → ℝ) : 0 ≤ scalarVariance μ x := by
  rw [variance_pairs]
  exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (h i) (h j)) (sq_nonneg _)) (by norm_num)

theorem variance_zero (h : ∀ i, 0 ≤ μ i) (x : A → ℝ) :
    scalarVariance μ x = 0 ↔ ∀ i j, 0 < μ i → 0 < μ j → x i = x j := by
  rw [variance_pairs,div_eq_zero_iff]
  have nn (i j : A) : 0 ≤ μ i * μ j * (x i - x j)^2 :=
    mul_nonneg (mul_nonneg (h i) (h j)) (sq_nonneg _)
  simp only [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nn i j)]
  simp only [sum_eq_zero_iff_of_nonneg (fun j _ => nn _ j),mem_univ,forall_const,
    OfNat.ofNat_ne_zero,false_or,or_false]
  constructor
  · intro hz i j hi hj
    have hsq := (mul_eq_zero.mp (hz i j)).resolve_left (mul_pos hi hj).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hs i j
    rcases (h i).eq_or_lt with hi|hi
    · rw [← hi,zero_mul,zero_mul]
    rcases (h j).eq_or_lt with hj|hj
    · rw [← hj,mul_zero,zero_mul]
    simp [hs i j hi hj]

theorem vector_variance_pairs (x : A → V) :
    vectorVariance μ x =
      (∑ i, ∑ j, μ i * μ j * dot (x i-x j) (x i-x j))/2 := by
  have h (i j : A) :
      μ i * μ j * dot (x i-x j) (x i-x j) =
        (μ i * dot (x i) (x i))*μ j + μ i*(μ j*dot (x j) (x j)) -
        2*(μ i*(μ j*dot (x i) (x j))) := by
    rw [vector_sub_sq]
    ring
  have h₁ : dot (∑ i, μ i • x i) (∑ i, μ i • x i) =
      ∑ i, ∑ j, μ i * (μ j * dot (x i) (x j)) := by
    rw [sum_dot]
    refine sum_congr rfl ?_
    intro i _
    simp only [dot_smul,dot_sum,dot_right_smul,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [vectorVariance,h₁]
  simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  ring

theorem vector_variance_nn (h : ∀ i, 0 ≤ μ i) (x : A → V) :
    0 ≤ vectorVariance μ x := by
  rw [vector_variance_pairs]
  exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (h i) (h j)) (positive _)) (by norm_num)

theorem vector_variance_zero (h : ∀ i, 0 ≤ μ i) (x : A → V) :
    vectorVariance μ x = 0 ↔ ∀ i j, 0 < μ i → 0 < μ j → x i = x j := by
  rw [vector_variance_pairs,div_eq_zero_iff]
  have nn (i j : A) : 0 ≤ μ i * μ j * dot (x i - x j) (x i - x j) :=
    mul_nonneg (mul_nonneg (h i) (h j)) (positive _)
  simp only [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nn i j)]
  simp only [sum_eq_zero_iff_of_nonneg (fun j _ => nn _ j),mem_univ,forall_const,
    OfNat.ofNat_ne_zero,false_or,or_false]
  constructor
  · intro hz i j hi hj
    have hsq := (mul_eq_zero.mp (hz i j)).resolve_left (mul_pos hi hj).ne'
    exact sub_eq_zero.mp ((dot_zero_iff _).mp hsq)
  · intro hs i j
    rcases (h i).eq_or_lt with hi|hi
    · rw [← hi,zero_mul,zero_mul]
    rcases (h j).eq_or_lt with hj|hj
    · rw [← hj,mul_zero,zero_mul]
    simp [hs i j hi hj,dot_zero_vec]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.variance_pairs
#print axioms Kasumi.GrainExchange.variance_nn
#print axioms Kasumi.GrainExchange.variance_zero
#print axioms Kasumi.GrainExchange.vector_variance_pairs
#print axioms Kasumi.GrainExchange.vector_variance_nn
#print axioms Kasumi.GrainExchange.vector_variance_zero
