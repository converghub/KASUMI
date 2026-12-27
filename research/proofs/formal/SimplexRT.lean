import SimplexFace

/-! RT0 supplies exactly the face increments. The second correction
vanishes in the normal direction on every face and removes all nonconstant
modes of the transformed divergence. All statements are local to one cell. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def rt (δ : Side I → ℝ) (i : I) (x : Pt I) :=
  fact (Fintype.card I - 1) * (incidence δ * x i - δ (some i))

variable {n k : ℕ} {x : Pt I} {f : Side I}

def updated (v : Field I) (δ : Side I → ℝ) (c : Index I n → ℝ) (i : I) (x : Pt I) :=
  v i x + rt δ i x + bubble (expansion c) i x

theorem poly_rt (δ : Side I → ℝ) (i : I) : Poly 1 (rt δ i) :=
  (poly_sub ((poly_coord i).scale _) (poly_const _ _)).scale _

omit [DecidableEq I] in
theorem normal_rt (δ : Side I → ℝ) (h : OnFace f x) :
    normal (rt δ) f x = fact (Fintype.card I - 1) * δ f := by
  cases f with
  | none =>
    have hx : ∑ i, x i = 1 := (sub_eq_zero.mp h).symm
    simp only [normal,rt,← mul_sum,sum_sub_distrib,hx,mul_one,incidence,add_sub_cancel_right]
  | some i =>
    have hx : x i = 0 := h
    simp [normal,rt,hx]

omit [DecidableEq I] in
theorem rate_rt (R : Rule I k) (δ : Side I → ℝ) (f : Side I) :
    rate R (rt δ) f = δ f := by
  have he := rule_local (p := normal (rt δ) f) (q := fun _ => fact (Fintype.card I - 1) * δ f)
    R (f := f) (fun _ _ h => normal_rt _ h)
  rw [rate,he,rule_const]
  field_simp [fact_nonzero]

theorem divergence_rt [Nonempty I] (δ : Side I → ℝ) (x : Pt I) :
    divergence (rt δ) x = fact (Fintype.card I) * incidence δ := by
  have he (i : I) : D i (rt δ i) x = fact (Fintype.card I - 1)*incidence δ := by
    have h := (((hasD_coord i i x).smul (incidence δ)).minus
      (hasD_const i (δ (some i)) x)).smul (fact (Fintype.card I - 1))
    simpa only [if_true,mul_one,sub_zero] using h.der
  simp only [divergence,he,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_assoc,fact_down _ Fintype.card_ne_zero]

theorem normal_updated (v : Field I) (δ : Side I → ℝ) (c : Index I n → ℝ) (h : OnFace f x) :
    normal (updated v δ c) f x = normal v f x + fact (Fintype.card I - 1) * δ f := by
  unfold updated
  rw [normal_add _ (bubble (expansion c)),normal_bubble _ h,add_zero,normal_add v (rt δ),
    normal_rt _ h]

theorem rate_updated (R : Rule I k) (v : Field I) (δ : Side I → ℝ)
    (c : Index I n → ℝ) (f : Side I) : rate R (updated v δ c) f = rate R v f + δ f := by
  unfold updated
  rw [rate_add _ _ (bubble (expansion c)),rate_bubble,add_zero,rate_add _ v (rt δ),rate_rt]

theorem apply_rows [Nonempty I] {v : Field I} (hv : ∀ i, Poly (n+1) (v i))
    (δ : Side I → ℝ) (c : Index I n → ℝ) (x : Pt I) :
    divergence (updated v δ c) x =
      localDiv (divergence v) c x + fact (Fintype.card I) * incidence δ := by
  have ht (i : I) := (hv i).add (poly_mono (poly_rt δ i) (Nat.succ_le_succ (Nat.zero_le n)))
  unfold updated localDiv
  rw [divergence_add ht (poly_bubble (poly_expansion c)),divergence_add hv (poly_rt δ)]
  simp only [divergence_rt]
  ring

theorem updated_divergence [Nonempty I] (hn : n ≠ 0) (R : Rule I (n+1))
    {v : Field I} (hv : ∀ i, Poly (n+1) (v i)) (δ : Side I → ℝ) (c : Index I n → ℝ) (x : Pt I) :
    divergence (updated v δ c) x =
      fact (Fintype.card I) * incidence (rate R (updated v δ c)) +
      response (sampleError (divergence v) c) x := by
  have h : rate R (updated v δ c) = fun f => rate R v f + δ f := funext (rate_updated _ _ _ _)
  have hd : Poly n (divergence v) := poly_divergence hv
  rw [apply_rows hv,local_div_exact hn hd,flux_green R hv,h,incidence_add]
  ring

theorem exact_update [Nonempty I] (hn : n ≠ 0) (R : Rule I (n+1))
    {v : Field I} (hv : ∀ i, Poly (n+1) (v i)) (δ : Side I → ℝ) (c : Index I n → ℝ)
    (he : ∀ a, assembled c a = divergence v (node a)) (x : Pt I) :
    divergence (updated v δ c) x =
      fact (Fintype.card I) * incidence (fun f => rate R v f + δ f) := by
  rw [updated_divergence hn R hv,show rate R (updated v δ c) = fun f => rate R v f + δ f from
    funext (rate_updated _ _ _ _)]
  simp [response,sampleError,he]

theorem divergence_iff [Nonempty I] (hn : n ≠ 0) (R : Rule I (n+1))
    {v : Field I} (hv : ∀ i, Poly (n+1) (v i)) (δ : Side I → ℝ) (c : Index I n → ℝ)
    (he : ∀ a, assembled c a = divergence v (node a)) (x : Pt I) :
    divergence (updated v δ c) x = 0 ↔ incidence (fun f => rate R v f + δ f) = 0 := by
  rw [exact_update hn R hv δ c he,mul_eq_zero]
  simp only [fact_nonzero,false_or]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.poly_rt
#print axioms Kasumi.Simplex.normal_rt
#print axioms Kasumi.Simplex.rate_rt
#print axioms Kasumi.Simplex.divergence_rt
#print axioms Kasumi.Simplex.normal_updated
#print axioms Kasumi.Simplex.rate_updated
#print axioms Kasumi.Simplex.apply_rows
#print axioms Kasumi.Simplex.updated_divergence
#print axioms Kasumi.Simplex.exact_update
#print axioms Kasumi.Simplex.divergence_iff
