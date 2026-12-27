import SimplexRadius

/-! The cap is the face opposite the origin. The coordinate faces are
opposite the other vertices. All oriented surface elements use the unit
parameter simplex; the cap Jacobian is included in its unnormalized normal. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Side (I : Type) := Option I

def incidence (v : Side I → ℝ) := v none + ∑ i, v (some i)

def OnFace (f : Side I) (x : Pt I) :=
  match f with
  | none => slack x = 0
  | some i => x i = 0

def normal (v : Field I) (f : Side I) (x : Pt I) :=
  match f with
  | none => ∑ i, v i x
  | some i => -v i x

def faceMoment (f : Side I) (a : Power I) :=
  match f with
  | none => moment (Fintype.card I - 1) a
  | some i => if a i = 0 then moment (Fintype.card I - 1) a else 0

structure Rule (I : Type) [Fintype I] (n : ℕ) where
  Q : Side I → Scalar I →ₗ[ℝ] ℝ
  localize : ∀ (f : Side I) (p : Scalar I), (∀ x, Inside x → OnFace f x → p x = 0) → Q f p = 0
  moments : ∀ (f : Side I) (a : Power I), total a ≤ n → Q f (mon a) = faceMoment f a

variable {m n : ℕ} {p q : Scalar I} {x : Pt I} {f : Side I}

omit [DecidableEq I] in
theorem incidence_add (v w : Side I → ℝ) :
    incidence (fun f => v f+w f) = incidence v + incidence w := by
  simp only [incidence,sum_add_distrib]
  ring

omit [DecidableEq I] in
theorem incidence_sub (v w : Side I → ℝ) :
    incidence (fun f => v f-w f) = incidence v - incidence w := by
  simp only [incidence,sum_sub_distrib]
  ring

omit [DecidableEq I] in
theorem normal_add (v w : Field I) (f : Side I) (x : Pt I) :
    normal (fun i y => v i y + w i y) f x = normal v f x + normal w f x := by
  cases f with
  | none => simp only [normal,sum_add_distrib]
  | some i => simp only [normal]; ring

theorem normal_bubble (p : Scalar I) (h : OnFace f x) : normal (bubble p) f x = 0 := by
  cases f with
  | none => exact bubble_cap _ h
  | some i => exact neg_eq_zero.mpr (bubble_side p (x := x) (i := i) h)

omit [DecidableEq I] in
theorem rule_const (R : Rule I n) (f : Side I) (c : ℝ) : R.Q f (fun _ => c) = c := by
  have ht : total (0 : Power I) = 0 := by simp [total]
  have h := R.moments f 0 (by simp [ht])
  rw [mon_zeroth _ ht] at h
  have he : faceMoment f 0 = 1 := by
    cases f <;> simp [faceMoment,moment_one _ _ ht]
  rw [he] at h
  have hs := (R.Q f).map_smul c (fun _ => 1)
  rw [h] at hs
  simpa [Pi.smul_def] using hs

omit [DecidableEq I] in
theorem rule_local (R : Rule I n) (h : ∀ x, Inside x → OnFace f x → p x = q x) :
    R.Q f p = R.Q f q := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact R.localize f _ fun y hI hy => sub_eq_zero.mpr (h y hI hy)

theorem coordinate_moment (R : Rule I n) (i : I) (a : Power I) (ha : total a ≤ n) :
    avg (D i (mon a)) = Fintype.card I *
      (R.Q none (mon a) - R.Q (some i) (mon a)) := by
  rw [R.moments _ _ ha,R.moments _ _ ha,D_mon,avg_scale (Poly.term _ le_rfl),avg_monomial]
  simp only [faceMoment]
  by_cases hi : a i = 0
  · simp [hi]
  rw [if_neg hi,sub_zero,moment_lower _ _ _ hi]
  have : Nonempty I := ⟨i⟩
  rw [side_factor Fintype.card_ne_zero]

theorem coordinate_green (R : Rule I n) (i : I) (hp : Poly n p) :
    avg (D i p) = Fintype.card I * (R.Q none p - R.Q (some i) p) := by
  induction hp with
  | term a ha => exact coordinate_moment R i a ha
  | @add u v h₁ h₂ ih₁ ih₂ =>
    rw [D_add h₁ h₂,avg_add (poly_D h₁ _) (poly_D h₂ _),ih₁,ih₂]
    change _ = _ * (R.Q none (u+v) - R.Q (some i) (u+v))
    rw [map_add,map_add]
    ring
  | @scale c u hu ih =>
    rw [D_scale hu,avg_scale (poly_D hu _),ih]
    change _ = _ * (R.Q none (c • u) - R.Q (some i) (c • u))
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring

def rate (R : Rule I n) (v : Field I) (f : Side I) :=
  R.Q f (normal v f) / fact (Fintype.card I - 1)

omit [DecidableEq I] in
theorem rate_add (R : Rule I n) (u v : Field I) (f : Side I) :
    rate R (fun i y => u i y + v i y) f = rate R u f + rate R v f := by
  have h : normal (fun i y => u i y + v i y) f = normal u f + normal v f :=
    funext fun y => normal_add u v f y
  unfold rate
  rw [h,map_add,add_div]

theorem rate_bubble (R : Rule I n) (p : Scalar I) (f : Side I) :
    rate R (bubble p) f = 0 := by
  rw [rate,R.localize f _ (fun _ _ h => normal_bubble p h),zero_div]

theorem flux_green [Nonempty I] (R : Rule I n) {v : Field I} (hv : ∀ i, Poly n (v i)) :
    avg (divergence v) = fact (Fintype.card I) * incidence (rate R v) := by
  unfold divergence
  rw [avg_sum _ (p := fun i => D i (v i)) (fun i _ => poly_D (hv i) i)]
  have hcap : normal v none = ∑ i, v i := by
    funext x; simp [normal,sum_apply]
  have hside (i : I) : normal v (some i) = -v i := rfl
  simp only [coordinate_green R _ (hv _),← mul_sum,sum_sub_distrib,incidence,rate,hcap,
    map_sum,hside,map_neg,div_eq_mul_inv,← sum_mul,sum_neg_distrib]
  rw [← fact_down (Fintype.card I) Fintype.card_ne_zero]
  field_simp [fact_nonzero]
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.incidence_add
#print axioms Kasumi.Simplex.incidence_sub
#print axioms Kasumi.Simplex.normal_add
#print axioms Kasumi.Simplex.normal_bubble
#print axioms Kasumi.Simplex.rule_const
#print axioms Kasumi.Simplex.rule_local
#print axioms Kasumi.Simplex.coordinate_moment
#print axioms Kasumi.Simplex.coordinate_green
#print axioms Kasumi.Simplex.rate_add
#print axioms Kasumi.Simplex.rate_bubble
#print axioms Kasumi.Simplex.flux_green
