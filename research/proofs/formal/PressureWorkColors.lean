import PressureWorkTestFields

/-! Independent colors, a sharper rowwise bound, and two always valid sign groups. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

variable {q r a : Vec V} {L K t : ℝ} (hq : Solves g u q) (hL : 0 < L)
  (hK : 0 < K) (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, row g i*a i ≤ K)
  (he : ∀ i, |r i-L*residual g u p i| ≤ t)

def robust (c : Finset V) (a r : Vec V) (t L K : ℝ) :=
  (∑ i ∈ c, a i*(max 0 (|r i|-t))^2)/(2*L^2*K)

def bucket (c : Finset V) (a r : Vec V) (t L K : ℝ) :=
  ((∑ i ∈ c, a i*(r i)^2)-2*t*∑ i ∈ c, a i*|r i|)/(2*L^2*K)

include hL hK ha in
omit [Fintype V] [Fintype E] in
theorem bucket_le (c : Finset V) (r : Vec V) (t : ℝ) :
    bucket c a r t L K ≤ robust c a r t L K := by
  unfold bucket robust
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (trim_improves (r i) t) (ha i)]

include hq hL hK ha hr he
theorem robust_bound (c : Finset V)
    (hc : Coherent g (slice c (fun i => trim t (r i)))) :
    robust c a r t L K ≤ gap g p q := by
  rw [robust,div_le_iff₀ (by positivity),mul_comm (gap ..)]
  refine le_trans ?_ (diagonal_test g u p hq hL hK ha hr hc)
  let f (i : V) :=
    let x := slice c (fun j => trim t (r j)) i
    a i*(2*x*(L*residual g u p i)-x^2)
  have hs : ∑ i ∈ c, f i = ∑ i, f i := by
    refine sum_subset (subset_univ c) ?_
    intro i _ hi
    simp [f,slice,hi]
  refine le_trans ?_ hs.le
  exact sum_le_sum fun i hi => by
    simpa only [f,slice,if_pos hi] using mul_le_mul_of_nonneg_left (trim_ok (he i)) (ha i)

theorem color_bound (c : Finset V) (hc : Independent g c) :
    bucket c a r t L K ≤ gap g p q :=
  (bucket_le hL hK ha c r t).trans (robust_bound g u p hq hL hK ha hr he c
    (independent_field g c hc _))

theorem signs :
    max (robust (positiveGroup r) a r t L K) (robust (negativeGroup r) a r t L K)
      ≤ gap g p q :=
  max_le (robust_bound g u p hq hL hK ha hr he _ (positive_field g r t))
    (robust_bound g u p hq hL hK ha hr he _ (negative_field g r t))

omit ha hr in
theorem single_bound (i : V) (hu : ∀ j, row g j ≤ K) :
    (max 0 (|r i|-t))^2/(2*L^2*K) ≤ gap g p q := by
  have hm := robust_bound g u p hq hL hK (fun _ => zero_le_one) (by simpa using hu)
    he {i} (independent_field g _ (singleton_color g i) _)
  simpa only [robust,sum_singleton,one_mul] using hm

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.bucket_le
#print axioms Kasumi.PressureWork.robust_bound
#print axioms Kasumi.PressureWork.color_bound
#print axioms Kasumi.PressureWork.signs
#print axioms Kasumi.PressureWork.single_bound
