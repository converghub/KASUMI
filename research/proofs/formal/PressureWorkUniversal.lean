import PressureWorkSigned

/-! The uncolored fallback needs only the sums already used for two colors. It remains valid on odd periods. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

variable {q r a : Vec V} {L K t : ℝ} (hq : Solves g u q) (hL : 0 < L)
  (hK : 0 < K) (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, row g i*a i ≤ K)
  (he : ∀ i, |r i-L*residual g u p i| ≤ t)

omit [Fintype E] in
theorem groups_sum (r w : Vec V) :
    ∑ i, w i = (∑ i ∈ positiveGroup r, w i)+(∑ i ∈ negativeGroup r, w i) := by
  rw [positiveGroup,negativeGroup,sum_filter,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> linarith

omit [Fintype E] in
theorem merged (r a : Vec V) (t L K : ℝ) :
    robust univ a r t L K = robust (positiveGroup r) a r t L K+
      robust (negativeGroup r) a r t L K := by
  unfold robust
  rw [groups_sum r,add_div]

include hq hL hK ha hr he
theorem global_bound :
    bucket univ a r t L K / 2 ≤ robust univ a r t L K / 2 ∧
    robust univ a r t L K / 2 ≤
      max (robust (positiveGroup r) a r t L K) (robust (negativeGroup r) a r t L K) ∧
    max (robust (positiveGroup r) a r t L K) (robust (negativeGroup r) a r t L K) ≤
      gap g p q := by
  refine ⟨div_le_div_of_nonneg_right (bucket_le hL hK ha _ r t) zero_le_two,
    ?_,signs g u p hq hL hK ha hr he⟩
  rw [merged]
  exact div_le_iff₀ two_pos |>.mpr (by
    rw [mul_two]
    exact add_le_add (le_max_left ..) (le_max_right ..))

theorem certified_colors (c d : Finset V) (hc : Independent g c) (hd : Independent g d)
    (i : V) (m : ℝ) (hm : 0 < m) (hb : ∀ j, row g j ≤ m) :
    max ((max 0 (|r i|-t))^2/(2*L^2*m))
      (max (bucket c a r t L K) (bucket d a r t L K)) ≤ gap g p q :=
  max_le (single_bound g u p hq hL hm he i hb)
    (max_le (color_bound g u p hq hL hK ha hr he c hc)
      (color_bound g u p hq hL hK ha hr he d hd))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.groups_sum
#print axioms Kasumi.PressureWork.merged
#print axioms Kasumi.PressureWork.global_bound
#print axioms Kasumi.PressureWork.certified_colors
