import ImpactTwinRun

/-! The exact interval persists for the coupled films. For each interior
fraction, the same shot and gases work simultaneously for every choice of
liquid equation of state and downstream controls. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b : Fluid} {x : ℝ}

def FilmAmbiguity (C : Controls) (A : StiffPhase.EOS) (r : ℝ) :=
  ∃ o : Shot, ∃ a b R : Fluid, 0 < o.p ∧ Realized C A o a b R ∧
    (incident o a).star R.load = r*o.d

theorem exponent_order (ha : Fits o a) (hb : Fits o b) (h : a.heat o.d < b.heat o.d) :
    a.g.γ < b.g.γ := by
  rcases lt_trichotomy a.g.γ b.g.γ with he|he|he
  · exact he
  · exact (h.ne ((ha.heat_iff hb).mpr (ha.unique hb he))).elim
  exact (lt_asymm h (hb.heat_strict ha he)).elim

theorem film_iff (C : Controls) (A : StiffPhase.EOS) (r : ℝ) :
    FilmAmbiguity C A r ↔ Ambiguous A r := by
  constructor
  · rintro ⟨o,a,b,R,hp,q,hx⟩
    obtain ⟨ha,hb,hg,e⟩ := q.identifies
    exact ⟨o,a,b,R,ha,hb,ha.heat_strict hb hg,hp,e.base,e.eos,e.mismatch,hx,
      e.crossing.symm.trans hx,fun L => (read_iff _ _ _ _ L).mpr e.crossing,
      density_strict ha hb hg _ e.mismatch e.crossing⟩
  rintro ⟨o,a,b,R,ha,hb,hh,hp,hr,hs,hn,hx,hy,_⟩
  exact ⟨o,a,b,R,hp,(realized_iff C).mpr ⟨ha,hb,exponent_order ha hb hh,
    hr,hs,hn,hx.trans hy.symm⟩,hx⟩

theorem film_spectrum (C : Controls) (A : StiffPhase.EOS) :
    {r | FilmAmbiguity C A r} = Ioo 0 (1/4) := by
  rw [←ambiguity_range A]
  ext r
  exact film_iff C A r

theorem prescribed_fraction (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hp : 0 < o.p) (hx : x ∈ Ioo (0:ℝ) (1/4))
    (hf : response o a (x*o.d) = response o b (x*o.d)) (A : StiffPhase.EOS) :
    ∃! R : Fluid, Receiver o a b A R ∧ (incident o a).star R.load = x*o.d ∧
      ∀ C : Controls, Realized C A o a b R := by
  obtain ⟨R,hR,hu⟩ := fixed_pair ha hb hg hp A
  obtain ⟨t,_,ht⟩ := blind_ordered ha hb hg
  have hr := hR.1
  have he := (star_equal _).mp hr.crossing
  have hL : (incident o a).star R.load ≠ o.d :=
    fun h => hr.mismatch ((((incident o a).matched _).mp h).trans ha.Z)
  have hD : x*o.d < o.d := mul_lt_of_lt_one_left o.rise (by linarith [hx.2])
  have h₁ := ((ht _ ((incident o a).star_pos _).le).mp he).resolve_left hL
  have h₂ := ((ht _ (mul_pos hx.1 o.rise).le).mp hf).resolve_left hD.ne
  exact ⟨R,⟨hr,h₁.trans h₂.symm,hR.2⟩,fun Q h => hu Q ⟨h.1,h.2.2⟩⟩

theorem small_films (hx : x ∈ Ioo (0:ℝ) (1/4)) :
    ∃ δ r : ℝ, 0 < δ ∧ 1 < r ∧ ∀ d ∈ Ioo 0 δ,
      ∃ o : Shot, ∃ a b : Fluid, o.d = d ∧ o.p = (d/2)^2 ∧ o.K = 1+d/2 ∧
        0 < o.p ∧ Fits o a ∧ Fits o b ∧ r*a.g.γ < b.g.γ ∧
        ∀ A : StiffPhase.EOS, ∃! R : Fluid, Receiver o a b A R ∧
          (incident o a).star R.load = x*o.d ∧ ∀ C : Controls, Realized C A o a b R := by
  obtain ⟨δ,r,hδ,hr,h⟩ := realize_fraction_small hx
  refine ⟨δ,r,hδ,hr,fun d hd => ?_⟩
  obtain ⟨o,a,b,ho,hp,hk,hp',ha,hb,hg,he⟩ := h d hd
  have hγ := (lt_mul_of_one_lt_left (zero_lt_one.trans a.g.exponent) hr).trans hg
  exact ⟨o,a,b,ho,hp,hk,hp',ha,hb,hg,prescribed_fraction ha hb hγ hp' hx he⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.exponent_order
#print axioms Kasumi.Impact.Echo.film_iff
#print axioms Kasumi.Impact.Echo.film_spectrum
#print axioms Kasumi.Impact.Echo.prescribed_fraction
#print axioms Kasumi.Impact.Echo.small_films
