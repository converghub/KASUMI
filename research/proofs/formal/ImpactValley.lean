import ImpactSoft

/-! The transmitted pressure at the middle exponent lies below
the larger endpoint pressure by a uniform quadratic amount. The
second receiver inherits this separation without a sign restriction
on its own reflection. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {L : Load} {a b c : Fluid} {x : ℝ}

theorem coord_sum (o : Shot) (x : ℝ) :
    coord o x + halfWidth o = (o.d-x) / modulus o := by
  unfold coord halfWidth
  ring

variable (ha : Fits o a) (hb : Fits o b) (hc : Fits o c)
    (hab : a.g.γ < b.g.γ) (hbc : b.g.γ < c.g.γ)
include ha hb hc hab hbc

theorem curved_response (hx : 0 ≤ x) (hd : x ≤ o.d) :
    triple a.g.γ b.g.γ c.g.γ * softFactor o * (o.d-x) ≤
      (c.g.γ-b.g.γ)*response o a x + (b.g.γ-a.g.γ)*response o c x -
      (c.g.γ-a.g.γ)*response o b x := by
  have p : Three a.g.γ b.g.γ c.g.γ (halfWidth o) :=
    ⟨shapes hb hab,shapes hc hbc⟩
  have he := mul_le_mul_of_nonneg_left (strong_curvature p (in_domain o hx hd)) (scale_pos o).le
  rw [coord_sum,chord] at he
  rw [rarefaction ha hx hd,rarefaction hb hx hd,rarefaction hc hx hd,softFactor]
  convert he using 1 <;> ring

theorem between (hx : 0 ≤ x) (hd : x ≤ o.d)
    (h₁ : (incident o a).star L ≤ x) (h₂ : (incident o c).star L ≤ x) :
    softFactor o * (o.d-x) * ((b.g.γ-a.g.γ)*(c.g.γ-b.g.γ)) ≤
      (incident o b).residual L x := by
  have he := curved_response ha hb hc hab hbc hx hd
  have r (f : Fluid) : (incident o f).residual L x = L.v x - response o f x := by
    rw [Incident.residual,response,show (incident o f).d = o.d from rfl]
    ring
  have l₁ := ((incident o a).compare_high L hx).mp h₁
  have l₂ := ((incident o c).compare_high L hx).mp h₂
  rw [r] at l₁ l₂ ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hab.trans hbc))
  unfold triple at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr hbc.le) l₁,
    mul_nonneg (sub_nonneg.mpr hab.le) l₂]

theorem deep_valley (hs : L.Z o.d < o.Z) :
    softGain o L * ((b.g.γ-a.g.γ)*(c.g.γ-b.g.γ)) ≤
      max ((incident o a).star L) ((incident o c).star L) - (incident o b).star L := by
  let x := max ((incident o a).star L) ((incident o c).star L)
  have xl : (incident o a).star L ≤ x := le_max_left _ _
  have xr : (incident o c).star L ≤ x := le_max_right _ _
  have hd : x < o.d := max_lt (soft_rise ha hs) (soft_rise hc hs)
  have hx := ((incident o a).star_pos L).le.trans xl
  have hr := between ha hb hc hab hbc hx hd.le xl xr
  have he := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)
  have hz := ((incident o b).compare_high L hx).mpr
    ((mul_nonneg (mul_nonneg (factor_positive o).le (sub_nonneg.mpr hd.le)) he.le).trans hr)
  have hb' := release_slope hb (soft_floor hb hs) hz hd.le
  rw [Incident.star_eq,sub_zero] at hb'
  have hm : softMismatch o L ≤ softSlope o L * (o.d-x) := by
    unfold x
    rcases max_choice ((incident o a).star L) ((incident o c).star L) with h|h
    · rw [h]; exact soft_separation ha hs
    rw [h]; exact soft_separation hc hs
  rw [softGain,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos (slope_pos o L))]
  change _ ≤ (x - _) * _
  have hi := mul_le_mul_of_nonneg_left (hr.trans hb') (slope_pos o L).le
  have hl := mul_le_mul_of_nonneg_right hm (mul_pos (factor_positive o) he).le
  linarith only [hi,hl]

theorem valley (hs : L.Z o.d < o.Z) :
    (incident o b).star L < max ((incident o a).star L) ((incident o c).star L) :=
  sub_pos.mp ((mul_pos (gain_pos hs) (mul_pos (sub_pos.mpr hab)
    (sub_pos.mpr hbc))).trans_le (deep_valley ha hb hc hab hbc hs))

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.coord_sum
#print axioms Kasumi.Impact.Echo.curved_response
#print axioms Kasumi.Impact.Echo.between
#print axioms Kasumi.Impact.Echo.deep_valley
#print axioms Kasumi.Impact.Echo.valley
