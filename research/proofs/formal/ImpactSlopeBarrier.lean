import ImpactValley

/-! A one-sided pressure minimum has a quantitative quadratic rise.
The reference exponent may be any point on a monotonicity branch,
including an endpoint. No differentiability in the gas law is assumed. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def signal (o : Shot) (L : Load) (a : Fluid) := (incident o a).star L

def foot (o : Shot) (p : Fluid → ℝ) (a c : Fluid) :=
  ∀ b, Fits o b → b.g.γ ∈ uIcc a.g.γ c.g.γ → p a ≤ p b

variable {o : Shot} {L : Load} {a b c : Fluid} {x : ℝ}

theorem chord_forward (ha : Fits o a) (hb : Fits o b) (hc : Fits o c)
    (hab : a.g.γ < b.g.γ) (hbc : b.g.γ < c.g.γ)
    (hx : 0 ≤ x) (hd : x ≤ o.d) (hv : response o a x ≤ response o b x) :
    softFactor o * (o.d-x) * ((c.g.γ-b.g.γ)*(c.g.γ-a.g.γ)) ≤
      response o c x - response o a x := by
  have p := curved_response ha hb hc hab hbc hx hd
  unfold triple at p
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [p,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (hab.trans hbc).le)]

theorem chord_reverse (ha : Fits o a) (hb : Fits o b) (hc : Fits o c)
    (hab : a.g.γ < b.g.γ) (hbc : b.g.γ < c.g.γ)
    (hx : 0 ≤ x) (hd : x ≤ o.d) (hv : response o c x ≤ response o b x) :
    softFactor o * (o.d-x) * ((b.g.γ-a.g.γ)*(c.g.γ-a.g.γ)) ≤
      response o a x - response o c x := by
  have p := curved_response ha hb hc hab hbc hx hd
  unfold triple at p
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hbc)
  linarith only [p,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (hab.trans hbc).le)]

theorem full_square {x y k e : ℝ} (h : x < y) (hk : 0 < k)
    (hp : ∀ t ∈ Ioo x y, k * ((y-t)*(y-x)) ≤ e) : k * (y-x)^2 ≤ e := by
  have ht := sub_pos.mpr h
  refine le_of_not_gt (fun hg => ?_)
  have he : 0 ≤ e := by
    obtain ⟨t,l,r⟩ := exists_between h
    exact le_trans (mul_nonneg hk.le (mul_nonneg (sub_nonneg.mpr r.le) ht.le)) (hp t ⟨l,r⟩)
  have hu := mul_pos hk ht
  have h₀ : x < y-e/(k*(y-x)) := by
    rw [lt_sub_comm,div_lt_iff₀ hu]
    linarith only [hg]
  obtain ⟨t,l,r⟩ := exists_between h₀
  have p := hp t ⟨l,r.trans_le (sub_le_self _ (div_nonneg he hu.le))⟩
  rw [lt_sub_comm,div_lt_iff₀ hu] at r
  linarith only [p,r]

theorem fills (ha : Fits o a) (hc : Fits o c) {t : ℝ} (ht : t ∈ Ioo a.g.γ c.g.γ) :
    t ∈ o.allowed :=
  o.open_allowed ⟨ha.allowed.1.trans ht.1,ht.2.trans_le hc.allowed.2.1⟩

theorem above (h : foot o (signal o L) a c)
    (hb : Fits o b) (hi : b.g.γ ∈ uIcc a.g.γ c.g.γ) :
    response o a (signal o L a) ≤ response o b (signal o L a) := by
  have hx := ((incident o a).star_pos L).le
  have hp := ((incident o b).compare_low L hx).mp (h b hb hi)
  unfold signal
  rw [←(transmitted L hx).mp rfl]
  rw [response]
  unfold Incident.residual at hp
  exact le_sub_iff_add_le'.mpr (sub_nonpos.mp hp)

theorem supporting_response (ha : Fits o a) (hc : Fits o c)
    (hs : L.Z o.d < o.Z) (h : foot o (signal o L) a c) :
    softFactor o * (o.d-signal o L a) * (c.g.γ-a.g.γ)^2 ≤
      response o c (signal o L a) - response o a (signal o L a) := by
  have hx := ((incident o a).star_pos L).le
  have hd := soft_rise ha hs
  have hk := mul_pos (factor_positive o) (sub_pos.mpr hd)
  rcases lt_trichotomy a.g.γ c.g.γ with hl|he|hr
  · apply full_square hl hk
    intro t ht
    have hb := Shot.fits (fills ha hc ht)
    have hi : t ∈ uIcc a.g.γ c.g.γ := by
      rw [uIcc_of_le hl.le]
      exact Ioo_subset_Icc_self ht
    exact chord_forward ha hb hc ht.1 ht.2 hx hd.le (above h hb hi)
  · rw [ha.unique hc he,sub_self,sub_self]
    simp
  rw [←neg_sub a.g.γ c.g.γ,neg_sq]
  apply full_square hr hk
  intro t ht
  have hr' : a.g.γ+c.g.γ-t ∈ Ioo c.g.γ a.g.γ := by
    constructor <;> linarith only [ht.1,ht.2]
  have hb := Shot.fits (fills hc ha hr')
  have hi : a.g.γ+c.g.γ-t ∈ uIcc a.g.γ c.g.γ := by
    rw [uIcc_of_ge hr.le]
    exact Ioo_subset_Icc_self hr'
  have hv := chord_reverse hc hb ha hr'.1 hr'.2 hx hd.le (above h hb hi)
  change softFactor o * _ * ((a.g.γ+c.g.γ-t-c.g.γ)*_) ≤ _ at hv
  rw [show a.g.γ+c.g.γ-t-c.g.γ = a.g.γ-t by ring] at hv
  exact hv

theorem side_gain (ha : Fits o a) (hc : Fits o c)
    (hs : L.Z o.d < o.Z) (h : foot o (signal o L) a c) :
    softGain o L * (c.g.γ-a.g.γ)^2 ≤ signal o L c - signal o L a := by
  have ht := supporting_response ha hc hs h
  have hx := h c hc right_mem_uIcc
  have hh := soft_rise hc hs
  have hv := release_slope hc (soft_floor ha hs) hx hh.le
  have hp : response o a (signal o L a) = L.v (signal o L a) :=
    ((transmitted L ((incident o a).star_pos L).le).mp rfl).symm
  have hg : (incident o c).residual L (signal o L a) =
      response o a (signal o L a) - response o c (signal o L a) := by
    rw [hp,Incident.residual,response,show (incident o c).d = o.d from rfl]
    ring
  unfold signal at ht hx hp hg hv ⊢
  rw [Incident.star_eq,hg,zero_sub,neg_sub] at hv
  rw [softGain,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos (slope_pos o L))]
  have h₀ := mul_le_mul_of_nonneg_left (ht.trans hv) (slope_pos o L).le
  have h₁ := mul_le_mul_of_nonneg_right (soft_separation ha hs)
    (mul_nonneg (factor_positive o).le (sq_nonneg (c.g.γ-a.g.γ)))
  linarith only [h₀,h₁]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.chord_forward
#print axioms Kasumi.Impact.Echo.chord_reverse
#print axioms Kasumi.Impact.Echo.full_square
#print axioms Kasumi.Impact.Echo.fills
#print axioms Kasumi.Impact.Echo.above
#print axioms Kasumi.Impact.Echo.supporting_response
#print axioms Kasumi.Impact.Echo.side_gain
