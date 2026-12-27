import SimplexRealMean
import SimplexAdvection

/-! The product rule has strictly positive weights. This argument applies
at every order with distinct interior nodes and moments through degree
2 n - 1. It also covers the four- and five-point rules used in the cells. -/
noncomputable section
namespace Kasumi.Simplex
open Finset intervalIntegral

variable {n k m : ℕ} {p : Scalar Unit} {α : Type} [Fintype α]

def along (p : Scalar Unit) (t : ℝ) := p (fun _ => t)
def density1 (k : ℕ) (t : ℝ) := (k : ℝ) * (1-t)^(k-1)

theorem weighted_continuous (hp : Poly m p) (k : ℕ) :
    Continuous (fun t => density1 k t * along p t) := by
  have h : Continuous (along p) :=
    (poly_contDiff hp).continuous.comp (continuous_pi fun _ => continuous_id)
  exact (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).mul h

theorem beta_density (hk : 0 < k) (a : ℕ) :
    (∫ t in (0:ℝ)..1, density1 k t * t^a) = betaMoment k a 0 := by
  have he : (fun t : ℝ => density1 k t * t^a) =
      fun t => (k:ℝ) * (t^a * (1-t)^(k-1)) := by funext t; unfold density1; ring
  rw [he,integral_const_mul,integrate_beta,one_pow,one_mul,beta_one,betaMoment,
    Nat.add_zero,Nat.add_zero,
    show 1+a+(k-1)=k+a by omega]
  ring

theorem segment_real (R : Segment α k m) (hk : 0 < k) (hp : Poly m p) :
    ∑ i, R.w i * along p (R.t i) = ∫ t in (0:ℝ)..1, density1 k t * along p t := by
  induction hp with
  | term a ha =>
    have hd : a () ≤ m := (exp_le a ()).trans ha
    have he : along (mon a) = fun t => t ^ a () := by funext t; simp [along,mon]
    rw [he,R.moments _ hd,beta_density hk]
  | @add p q hp hq ih₁ ih₂ =>
    have he : along (fun x => p x + q x) = fun t => along p t + along q t := rfl
    simp only [he,mul_add,sum_add_distrib,ih₁,ih₂]
    rw [integral_add ((weighted_continuous hp _).intervalIntegrable _ _)
      ((weighted_continuous hq _).intervalIntegrable _ _)]
  | @scale c p _ ih =>
    have he : along (fun x => c*p x) = fun t => c*along p t := rfl
    simp only [he,mul_left_comm _ c,← mul_sum,ih,integral_const_mul]

def vanished (r : Fin n → ℝ) (i : Fin n) (x : Pt Unit) :=
  ∏ j ∈ univ.erase i, (x () - r j)^2

theorem vanished_degree (r : Fin n → ℝ) (i : Fin n) :
    Poly (2*n-1) (vanished r i) := by
  have h (j : Fin n) (_ : j ∈ univ.erase i) :
      Poly 2 (fun x : Pt Unit => (x () - r j)^2) := by
    have ht := poly_sub (poly_coord ()) (poly_const 1 (r j))
    simp only [sq]
    exact poly_mul ht ht
  apply poly_mono (poly_prod _ h)
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem gauss_weight (hk : 0 < k) (R : Segment (Fin n) k (2*n-1))
    (hi : InteriorNodes R) (i : Fin n) : 0 < R.w i := by
  have hp : 0 < along (vanished R.t i) (R.t i) := by
    simp only [along,vanished]
    exact prod_pos fun j hj => sq_pos_of_ne_zero (sub_ne_zero.mpr
      (hi.1.injective.ne (Ne.symm (mem_erase.mp hj).1)))
  have ht : 0 < (∫ t in (0:ℝ)..1, density1 k t * along (vanished R.t i) t) := by
    refine integral_pos zero_lt_one (weighted_continuous (vanished_degree _ i) _).continuousOn
      (fun t h => ?_) ⟨R.t i,R.inside i,?_⟩
    · simp only [along,vanished]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr h.2) _))
        (prod_nonneg (fun _ _ => sq_nonneg _))
    · exact mul_pos (mul_pos (by exact_mod_cast hk)
        (pow_pos (sub_pos.mpr (hi.2 i).2) _)) hp
  have he := segment_real R hk (vanished_degree R.t i)
  rw [sum_eq_single_of_mem i (mem_univ i) (by
    intro j hj h
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨h,hj⟩)
      (by simp)))] at he
  rw [← he] at ht
  exact pos_of_mul_pos_left ht hp.le

theorem order4_positive (hk : 1 ≤ k) (hm : k ≤ 3) (i : Fin 4) :
    0 < (order4 hk hm).w i :=
  gauss_weight hk (order4 hk hm) (order4_interior hk hm) i

theorem order5_positive (hk : 1 ≤ k) (hm : k ≤ 3) (i : Fin 5) :
    0 < (order5 hk hm).w i :=
  gauss_weight hk (order5 hk hm) (order5_interior hk hm) i

end Kasumi.Simplex

#print axioms Kasumi.Simplex.weighted_continuous
#print axioms Kasumi.Simplex.beta_density
#print axioms Kasumi.Simplex.segment_real
#print axioms Kasumi.Simplex.vanished_degree
#print axioms Kasumi.Simplex.gauss_weight
#print axioms Kasumi.Simplex.order4_positive
#print axioms Kasumi.Simplex.order5_positive
