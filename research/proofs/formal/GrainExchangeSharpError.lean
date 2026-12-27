import GrainExchangeMode

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

open Module ExactCG FullKrylov
variable (d : Point B → ℝ) (t : ℝ)

/-! Sharp reference-free constant for the full class of majorizing
diagonals. At each t>0 there is a finite, compatible, nonzero example
attaining equality with the inexpensive trial J=0. -/

theorem mode_window {J : Impulses B} (hd : ∀ q, 0 < d q)
    (he : act a d J = min t 1 • J) (h : dragLaw a u z d t J) :
    residualSq a u z d t 0 = stateCap t * stateError a u z 0 J := by
  rw [residualSq,consistency _ _ _ _ _ _ _ h,implicit_eval,state_error,sub_zero,he,
    ← add_smul,norm_scale,← form_apply _ _ _ _ hd,he,map_smul,smul_eq_mul]
  unfold weightedSq stateCap
  by_cases ht : t ≤ 1
  · rw [if_pos ht,min_eq_left ht]
    ring
  · rw [if_neg ht,min_eq_right (le_of_not_ge ht)]
    ring

theorem state_distinct {J : Impulses B} (hd : ∀ q, 0 < d q) (ht : 0 < t)
    (he : act a d J = min t 1 • J) (hj : J ≠ 0) :
    0 < stateError a u z 0 J := by
  rw [state_error,sub_zero,← form_apply _ _ _ _ hd,he,map_smul,smul_eq_mul]
  exact mul_pos (lt_min ht zero_lt_one) (form_pos a d J hd hj)

theorem mode_majorant {k e : ℝ} (h : uniformRatio a k) (he : 0 < e) (hu : e ≤ 1)
    (q : Point B) : factor a q ≤ (1+k)/e := by
  rw [← plug_factor a h q,le_div_iff₀ he]
  exact mul_le_of_le_one_right (factor_pos a q).le hu

omit [Fintype B] in
theorem mode_nonzero [Nonempty B] : together a (unit 0) ≠ 0 := by
  intro hz
  obtain ⟨b⟩ := ‹Nonempty B›
  let q : Point B := (b,0,true)
  have h := congrFun (congrFun hz q) 0
  change nodeMass a.body q * 1 = 0 at h
  rw [mul_one] at h
  exact (point_positive _ _).ne' h

theorem sharp_window (g : B → Grain) [Nonempty B] {k : ℝ} (hk : 0 < k) (ht : 0 < t) :
    let a := packed g hk
    ∃ d : Point B → ℝ, ∃ u : Slot → ℝ, ∃ K : Impulses B,
      (∀ q, factor a q ≤ d q) ∧ Closed a.grid u ∧ dragLaw a u 0 d t K ∧
        0 < stateError a u 0 0 K ∧ stateError a u 0 0 K = residualSq a u 0 d t 0 / stateCap t := by
  let p := packed g hk
  let e := min t 1
  have he : 0 < e := lt_min ht zero_lt_one
  let d := fun _ : Point B => (1+k)/e
  let u := stream p (((e+t)*((1+k)/e)) • unit 0)
  let K := together p (unit 0)
  have hf : ∀ f, p.grid.free f = true := fun _ => rfl
  have hr : uniformRatio p k := packed_ratio g hk
  have hg : ∀ q, factor p q ≤ d q := mode_majorant p hr he (min_le_right _ _)
  have hd (q) := (factor_pos p q).trans_le (hg q)
  have h : dragLaw p u 0 d t K := plug_solution p hf hr _ _ _ he
  have hm : act p d K = min t 1 • K := plug_eigen p hf hr _ _
  refine ⟨d,u,K,hg,all_free p hf _,h,state_distinct p _ _ d _ hd ht hm (mode_nonzero p),?_⟩
  rw [mode_window p _ _ _ _ hd hm h,mul_div_cancel_left₀ _ (cap_positive t ht).ne']

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.mode_window
#print axioms Kasumi.GrainExchange.state_distinct
#print axioms Kasumi.GrainExchange.mode_majorant
#print axioms Kasumi.GrainExchange.mode_nonzero
#print axioms Kasumi.GrainExchange.sharp_window
