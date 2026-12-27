import GrainExchangePosterior

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

open Module ExactCG FullKrylov
variable (d : Point B → ℝ) (t : ℝ)

/-! The nonnegative packet and face gaps give an upper spectral window
without a computed eigenvalue. For t≥1 this improves the residual bound;
the same estimate gives a contraction that avoids dot-product reductions. -/

variable (J K : Impulses B)

def stateCap (t : ℝ) := if t ≤ 1 then 4*t else (1+t)^2
def sweep (J : Impulses B) := (1+t)⁻¹ • (J - act a d J + drive a u z d)

theorem cap_positive (ht : 0 < t) : 0 < stateCap t := by
  unfold stateCap
  split <;> positivity

theorem norm_scale (s : ℝ) : weightedSq a d (s • J) = s^2 * weightedSq a d J := by
  simp only [weightedSq,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

variable (hg : ∀ q, factor a q ≤ d q)
include hg

theorem firm :
    weightedSq a d (act a d J) ≤ pair J (gram a J) ∧
    pair J (gram a J) ≤ weightedSq a d J := by
  have hd := fun q => (factor_pos a q).trans_le (hg q)
  constructor
  · have h := gram_nn a (J - act a d J)
    rw [← form_apply _ _ _ _ hd] at h
    simp only [map_sub,LinearMap.sub_apply,act_symmetric a d J (act a d J) hd] at h
    rw [← form_apply _ _ _ _ hd,weightedSq]
    linarith only [h,act_majorized a d (act a d J) hg]
  · rw [← form_apply _ _ _ _ hd]
    exact act_majorized a d J hg

theorem sweep_nonexpansive :
    weightedSq a d (J-act a d J) ≤ weightedSq a d J - pair J (gram a J) := by
  have hd := fun q => (factor_pos a q).trans_le (hg q)
  have h := (firm a d J hg).1
  rw [← form_apply _ _ _ _ hd] at h
  rw [← form_apply _ _ _ _ hd]
  unfold weightedSq at *
  simp only [map_sub,LinearMap.sub_apply,form_symmetry a d (act a d J) J]
  linarith only [h]

theorem sweep_contraction :
    weightedSq a d (sweep a u z d t J - sweep a u z d t K) ≤
      ((1+t)⁻¹)^2 * (weightedSq a d (J-K) - stateError a u z K J) := by
  rw [sweep,sweep,← smul_sub,add_sub_add_right_eq_sub,norm_scale,state_error]
  have h := sweep_nonexpansive a d (J-K) hg
  rw [map_sub (act a d),sub_sub_sub_comm] at h
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem residual_refined (h : dragLaw a u z d t K) :
    residualSq a u z d t J - (1+t)^2 * stateError a u z J K =
      weightedSq a d (act a d (K-J) + (-1:ℝ) • (K-J)) +
      (t^2 - 1) * (weightedSq a d (K-J) - stateError a u z J K) := by
  have hd := fun q => (factor_pos a q).trans_le (hg q)
  rw [residual_exact _ _ _ _ _ _ _ hd h,expanded_sq,form_symmetry,form_apply _ _ _ _ hd,
    state_error]
  ring

theorem window_bound (ht : 0 < t) (h : dragLaw a u z d t K) :
    stateError a u z J K ≤ residualSq a u z d t J / stateCap t := by
  have hd := fun q => (factor_pos a q).trans_le (hg q)
  by_cases hx : t ≤ 1
  · rw [stateCap,if_pos hx]
    exact state_bound _ _ _ _ _ _ _ hd ht h
  rw [le_div_iff₀ (cap_positive t ht),mul_comm,← sub_nonneg,stateCap,if_neg hx,
    residual_refined _ _ _ _ _ _ _ hg h,state_error]
  exact add_nonneg (form_nn _ _ _ hd)
    (mul_nonneg (by nlinarith [lt_of_not_ge hx]) (sub_nonneg.mpr (firm a d (K-J) hg).2))

omit hg in
theorem sweep_fixed (ht : 0 < t) (h : dragLaw a u z d t K) :
    sweep a u z d t K = K := by
  have he : drive a u z d = act a d K + t • K := h.symm
  have hs : K + t • K = (1+t) • K := by rw [add_smul,one_smul]
  rw [sweep,he,← add_assoc,sub_add_cancel,hs,smul_smul,
    inv_mul_cancel₀ (add_pos zero_lt_one ht).ne',one_smul]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.cap_positive
#print axioms Kasumi.GrainExchange.norm_scale
#print axioms Kasumi.GrainExchange.firm
#print axioms Kasumi.GrainExchange.sweep_nonexpansive
#print axioms Kasumi.GrainExchange.sweep_contraction
#print axioms Kasumi.GrainExchange.residual_refined
#print axioms Kasumi.GrainExchange.window_bound
#print axioms Kasumi.GrainExchange.sweep_fixed
