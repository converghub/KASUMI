import ImpactBend

/-! An explicit lower bound for the release chord. It uses the
available expansion interval only and remains positive for every
nonzero release, even when the measured base pressure is zero. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set

variable {a b c h t g : ℝ}

theorem factorization (hg : 1 < g) (h t : ℝ) :
    logSlope g h t = (primitive h g t + barrier g t)/2 := by
  have := zero_lt_one.trans hg
  unfold logSlope primitive barrier
  field_simp
  ring

theorem density_floor (p : Range a b h) (ht : t ∈ Icc (-h) h) :
    1/2 ≤ density a h t := by
  have ha := zero_lt_one.trans p.first
  have hw := p.width
  have hp := (domain p ht).1
  have h₁ : 1-a*t ≤ 1+a*h := by
    linarith only [mul_le_mul_of_nonneg_left ht.1 ha.le]
  have h₂ := (mul_lt_mul_of_pos_right p.order hw).trans p.sound
  have hn := div_nonneg (sub_nonneg.mpr (Real.log_le_log hp h₁)) ha.le
  apply le_trans _ (Real.add_one_le_exp (logSlope a h t))
  rw [factorization p.first]
  unfold primitive barrier
  linarith only [hn,h₁,h₂,Real.log_le_sub_one_of_pos hp]

theorem log_chord (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    triple a b c * t^2 / 32 ≤ chord a b c (fun g => logSlope g h t) := by
  have h₁ := primitive_bound p ht
  have h₂ := barrier_bound p ht
  unfold delta chord at h₁ h₂
  rw [chord,factorization p.left.first,factorization p.right.first,
    factorization (p.right.first.trans p.right.order)]
  linarith only [h₁,h₂]

theorem bend_tangent (g b h t : ℝ) :
    density b h t * (logSlope g h t-logSlope b h t + 1) ≤ density g h t := by
  rw [density,density]
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add,add_sub_cancel]

theorem density_chord (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    triple a b c * t^2 / 64 ≤ chord a b c (fun g => density g h t) := by
  have g := log_chord p ht
  have hg := mul_nonneg (triple_pos p).le (sq_nonneg t)
  have hb := mul_le_mul (density_floor p.right ht) g (by positivity)
    (Real.exp_pos _).le
  have ha := mul_le_mul_of_nonneg_left (bend_tangent a b h t) (sub_nonneg.mpr p.right.order.le)
  have hc := mul_le_mul_of_nonneg_left (bend_tangent c b h t) (sub_nonneg.mpr p.left.order.le)
  change 1/2 * _ ≤ density b h t * _ at hb
  unfold chord at hb ⊢
  linarith only [ha,hb,hc]

theorem speed_chord (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    triple a b c * (t^3 + h^3) / 192 ≤ chord a b c (fun g => speed g h t) := by
  let f := fun x => delta a b c (fun g => speed g h) x - triple a b c * x^3 / 192
  let g := fun x => chord a b c (fun j => density j h x) - triple a b c * x^2 / 64
  have d (x : ℝ) (hx : x ∈ Icc (-h) t) : HasDerivAt f (g x) x := by
    obtain ⟨ha,hb,hc,_⟩ := sizes p (t := x) ⟨hx.1,hx.2.trans ht.2⟩
    have k := chord_deriv (f := fun j => speed j h) (g := fun j => density j h x)
      (speed_deriv h p.left.first ha) (speed_deriv h p.right.first hb)
      (speed_deriv h (p.right.first.trans p.right.order) hc)
    apply (k.sub ((((hasDerivAt_id' x).pow 3).const_mul (triple a b c)).div_const 192)).congr_deriv
    unfold g
    ring
  have q := weakInc ht.1 d (fun x hx => sub_nonneg.mpr
    (density_chord p (t := x) ⟨hx.1.le,hx.2.le.trans ht.2⟩))
  have e : delta a b c (fun j => speed j h) (-h) = 0 := by
    simp only [delta,chord,origin p.left.first p.left.width,origin p.right.first p.left.width,
      origin (p.right.first.trans p.right.order) p.left.width,mul_zero,add_zero,sub_zero]
  unfold f at q
  rw [e] at q
  unfold delta at q
  linarith only [q]

theorem strong_curvature (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    triple a b c * h^2 * (t+h) / 256 ≤ chord a b c (fun g => speed g h t) := by
  refine le_trans ?_ (speed_chord p ht)
  have e : 0 ≤ t+h := by linarith only [ht.1]
  linarith only [mul_nonneg (mul_nonneg (triple_pos p).le e) (sq_nonneg (2*t-h))]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.factorization
#print axioms Kasumi.Impact.Echo.density_floor
#print axioms Kasumi.Impact.Echo.log_chord
#print axioms Kasumi.Impact.Echo.bend_tangent
#print axioms Kasumi.Impact.Echo.density_chord
#print axioms Kasumi.Impact.Echo.speed_chord
#print axioms Kasumi.Impact.Echo.strong_curvature
