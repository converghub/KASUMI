import ImpactRelayBands

/-! Only the decreasing branch is possible in the upper part of a
release. A measured interval can give this guarantee even when the
receiver is not known in advance to exclude a blind pressure. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {L : Load} {a b R : Fluid} {x y e : ℝ}

theorem response_order (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hx : o.d/4 ≤ x) (hd : x < o.d) : response o b x < response o a x := by
  obtain ⟨z,hz,he,lo,_⟩ := crossing (shapes hb hg)
  have hp := positive o
  have hz' := quarter_cut (shapes hb hg) ⟨(neg_lt_zero.mpr hp).trans hz.1,hz.2⟩ he
  have hi : coord o x ∈ Ioo (-halfWidth o) z := by
    constructor
    · exact (order o).lt_iff_lt.mp (by rw [coordinate,(limits o).1]; exact hd)
    have hs : pressure o (halfWidth o/2) = o.d/4 := by
      rw [pressure,←mul_div_assoc,width_eq]
      ring
    exact ((order o).le_iff_le.mp (by rw [hs,coordinate]; exact hx)).trans_lt hz'
  have hv : 0 ≤ x := le_trans (by have := o.rise; positivity : 0 ≤ o.d/4) hx
  rw [rarefaction hb hv hd.le,rarefaction ha hv hd.le]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (lo _ hi) (scale_pos o)) _

theorem falls (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hs : L.Z o.d < o.Z) (hx : o.d/4 ≤ signal o L b) :
    signal o L b < signal o L a := by
  have r := response_order ha hb hg hx (soft_rise hb hs)
  have hx' := ((incident o b).star_pos L).le
  have ht : L.v (signal o L b) = response o b (signal o L b) := (transmitted L hx').mp rfl
  rw [←ht,response] at r
  apply lt_of_not_ge
  intro e
  have s := ((incident o a).compare_high L hx').mp e
  change 0 ≤ (incident o a).post.curve (signal o L b - o.d) +
    L.v (signal o L b) - (incident o a).v at s
  linarith only [r,s]

theorem upper_down (ha : Fits o a) (hs : L.Z o.d < o.Z)
    (hx : o.d/4 ≤ signal o L a) : down o (signal o L) a := by
  intro b hb e
  rcases e.eq_or_lt with h|h
  · rw [hb.unique ha h]
  exact (falls hb ha h hs hx).le

theorem down_band (h : ∀ f, Fits o f → |signal o L f-y| ≤ e → o.d/4 ≤ signal o L f)
    (hs : L.Z o.d < o.Z) :
    candidates o (signal o L) y e = band o (signal o L) y e false := by
  ext g
  constructor
  · rintro ⟨a,ha,rfl,he⟩
    exact ⟨a,ha,rfl,he,upper_down ha hs (h _ ha he)⟩
  rintro ⟨a,ha,rfl,he,_⟩
  exact ⟨a,ha,rfl,he⟩

theorem one_band (hs : L.Z o.d < o.Z) (h : o.Z/2 ≤ L.Z o.d ∨ o.d/4 ≤ y-e) :
    let p := signal o L
    let v := spectralWidth (softGain o L) e
    OrdConnected (candidates o p y e) ∧ ∀ x ∈ candidates o p y e, ∀ z ∈ candidates o p y e,
      |z-x| ≤ v ∧ |o.loss z-o.loss x| ≤ o.breadth v := by
  have q (a : Fluid) (ha : Fits o a) (he : |signal o L a-y| ≤ e) : o.d/4 ≤ signal o L a := by
    rcases h with h|h
    · exact (avoids_blind ha L h).le
    linarith only [h,(abs_le.mp he).1]
  dsimp only
  rw [down_band q hs]
  exact ⟨interval (signal_valley hs) _ _ _,fun _ hx _ hz => band_width (signal_valley hs) hx hz⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.response_order
#print axioms Kasumi.Impact.Echo.falls
#print axioms Kasumi.Impact.Echo.upper_down
#print axioms Kasumi.Impact.Echo.down_band
#print axioms Kasumi.Impact.Echo.one_band
