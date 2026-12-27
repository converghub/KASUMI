import SimplexPermutation

/-! A face quadrature integrates homogeneous barycentric monomials
independently of which vertex is the origin. The auxiliary rule of one
higher degree is used solely to invoke the ambient divergence identity. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n m k : ℕ} {x : Pt I} {f : Side I} {p : Scalar I}

theorem ray_div (f : Side I) (x : Pt I) :
    divergence (ray f) x = Fintype.card I := by
  have he (i : I) : D i (ray f i) x = 1 := by
    simpa only [if_true,sub_zero] using ((hasD_coord i i x).minus (hasD_const i (knot f i) x)).der
  simp only [divergence,he,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem ray_flux (R : Rule I k) (f : Side I) (p : Scalar I) :
    incidence (rate R (carry (ray f) p)) = R.Q f p / fact (Fintype.card I - 1) := by
  have h (g : Side I) :
      rate R (carry (ray f) p) g =
        if g = f then R.Q f p / fact (Fintype.card I - 1) else 0 := by
    by_cases h : g = f
    · subst g
      rw [if_pos rfl,rate,rule_local (p := normal (carry (ray f) p) f) (q := p) R
        (fun y _ hy => by rw [normal_carry,normal_ray _ hy,if_pos rfl,one_mul])]
    · have hz := R.localize g (normal (carry (ray f) p) g)
        (fun y _ hy => by rw [normal_carry,normal_ray _ hy,if_neg h,zero_mul])
      rw [if_neg h,rate,hz,zero_div]
  rw [← show ∑ g, rate R (carry (ray f) p) g =
    incidence (rate R (carry (ray f) p)) from Fintype.sum_option _]
  simp [h]

theorem ray_green [Nonempty I] (R : Rule I k) (f : Side I) (hp : Poly n p) (hk : n+1 ≤ k) :
    avg (divergence (carry (ray f) p)) = Fintype.card I * R.Q f p := by
  have hv := poly_carry (ray_degree f) hp
  rw [flux_green R (fun i => poly_mono (hv i) (by omega)),ray_flux,
    ← fact_down (Fintype.card I) Fintype.card_ne_zero]
  field_simp [fact_nonzero]
  ring

theorem facet_moment_high [Nonempty I] (R : Rule I k) (f : Side I) (r : Power (Side I))
    (hk : total r+1 ≤ k) :
    R.Q f (baryMon r) = if r f = 0 then moment (Fintype.card I-1) r else 0 := by
  by_cases h : r f = 0
  · have he : divergence (carry (ray f) (baryMon r)) =
        fun y => ((Fintype.card I : ℝ) + total r) * baryMon r y := by
      rw [carry_div (ray_degree f) (poly_baryMon r)]
      funext y
      simp only [ray_div,ray_monomial,removed,h,Nat.cast_zero,zero_mul,sub_zero,add_mul]
    have hd := ray_green R f (poly_baryMon r) hk
    rw [he,avg_scale (poly_baryMon r),avg_baryMon,← side_factor Fintype.card_ne_zero] at hd
    rw [if_pos h]
    exact mul_left_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := I))) hd.symm
  · rw [if_neg h]
    exact R.localize f _ fun y _ hy => prod_eq_zero (mem_univ f)
      (by rw [face_iff.mp hy,zero_pow h])

theorem facet_moment [Nonempty I] (R : Rule I m) (S : Rule I k)
    (f : Side I) (r : Power (Side I)) (hm : total r ≤ m) (hk : total r+1 ≤ k) :
    R.Q f (baryMon r) = if r f = 0 then moment (Fintype.card I-1) r else 0 := by
  rw [same_rule R S f hm (by omega) (poly_baryMon r),facet_moment_high S _ _ hk]

omit [DecidableEq I] in
theorem total_labels (r : Power (Side I)) (e : Labels I) : total (r ∘ e) = total r :=
  Equiv.sum_comp e r

omit [DecidableEq I] in
theorem moment_labels (r : Power (Side I)) (e : Labels I) (d : ℕ) :
    moment d (r ∘ e) = moment d r := by
  rw [moment,moment,total_labels,show numerator (r ∘ e) = numerator r
    from Equiv.prod_comp e (fun g => fact (r g))]

omit [DecidableEq I] in
theorem bary_labels (r : Power (Side I)) (e : Labels I) :
    baryMon r ∘ remap e = baryMon (r ∘ e) := by
  funext y
  rw [Function.comp_apply,baryMon,← Equiv.prod_comp e (fun g => bary g (remap e y) ^ r g)]
  simp only [mapped_bary,baryMon,Function.comp_apply]

omit [DecidableEq I] in
theorem bary_inclusion (a : Power I) :
    ∃ r : Power (Side I), total r = total a ∧ baryMon r = mon a := by
  refine ⟨fun g => g.elim 0 a,?_,?_⟩
  · simp [bary_total]
  · rw [bary_expansion]; funext x; simp [extended]

theorem remap_integral [Nonempty I] (R : Rule I m) (S : Rule I k)
    (e : Labels I) (f : Side I) (hp : Poly n p) (hm : n ≤ m) (hk : n+1 ≤ k) :
    R.Q f (p ∘ remap e) = R.Q (e f) p := by
  induction hp with
  | term a ha =>
    obtain ⟨r,hr,he⟩ := bary_inclusion a
    rw [← he,bary_labels,facet_moment R S _ _ (by rw [total_labels,hr]; omega)
      (by rw [total_labels,hr]; omega),facet_moment R S _ _ (by omega) (by omega),moment_labels]
    rfl
  | @add p q _ _ ih₁ ih₂ =>
    change R.Q f (p ∘ remap e + q ∘ remap e) = R.Q (e f) (p+q)
    rw [map_add,map_add,ih₁,ih₂]
  | @scale c p _ ih =>
    change R.Q f (c • (p ∘ remap e)) = R.Q (e f) (c • p)
    rw [map_smul,map_smul,ih]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.ray_div
#print axioms Kasumi.Simplex.ray_flux
#print axioms Kasumi.Simplex.ray_green
#print axioms Kasumi.Simplex.facet_moment_high
#print axioms Kasumi.Simplex.facet_moment
#print axioms Kasumi.Simplex.total_labels
#print axioms Kasumi.Simplex.moment_labels
#print axioms Kasumi.Simplex.bary_labels
#print axioms Kasumi.Simplex.bary_inclusion
#print axioms Kasumi.Simplex.remap_integral
