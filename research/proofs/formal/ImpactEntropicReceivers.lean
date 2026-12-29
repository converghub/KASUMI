import ImpactEntropicBlind

/-! For fixed upstream liquid pressure and EOS, vary just its
density. At the entropy crossover the two admissible densities
are exactly the mechanical ones. Off the crossover there is none.
This includes zero physical pressure whenever the receiver is active. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo Set

variable {o : Shot} {a b R : Fluid}

theorem matched_criterion (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hr : R.p = o.p) (C : Controls) :
    matched C o a b R ↔ halfWidth o = critical a.g.exponent hg ∧ R.load.Z o.d = o.Z := by
  constructor
  · rintro ⟨S,T,u,v,q,h,hr',hz,_⟩
    rw [hr'] at hz
    exact ⟨(production_order ha hb hg).2.1.mp ((full_test q h.arrive).mp h.all_entries),hz⟩
  rintro ⟨hx,hz⟩
  rw [Fluid.load_Z] at hz
  exact matched_run ha hb hg ((production_order ha hb hg).2.1.mpr hx) hr hz C

theorem unmatched_criterion (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hr : R.p = o.p) (C : Controls) :
    unmatched C o a b R ↔ halfWidth o = critical a.g.exponent hg ∧
      R.load.Z o.d ≠ o.Z ∧ (incident o a).star R.load = (incident o b).star R.load := by
  constructor
  · rintro ⟨S,T,u,v,q,h,rfl,hz,_⟩
    exact ⟨(production_order ha hb hg).2.1.mp
      ((full_test q.aligned h.arrive).mp h.all_entries),hz,q.twin.crossing⟩
  rintro ⟨hx,hz,he⟩
  have h : Realized C R.g o a b R := (realized_iff C).mpr ⟨ha,hb,hg,hr,rfl,hz,he⟩
  exact unmatched_run C h ((production_order ha hb hg).2.1.mpr hx)

theorem density_spectrum (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hr : R.p = o.p) :
    let ρ₀ := required R o.d o.piston
    ∃ ρ₁ ∈ Ioo 0 (ρ₀/4), ∀ C : Controls, ∀ ρ, ∀ hp : 0 < ρ,
      (matched C o a b (receiver R ρ hp) ↔ halfWidth o = critical a.g.exponent hg ∧ ρ = ρ₀) ∧
      (unmatched C o a b (receiver R ρ hp) ↔ halfWidth o = critical a.g.exponent hg ∧ ρ = ρ₁) := by
  have hn : a ≠ b := fun h => hg.ne (congrArg (fun f : Fluid => f.g.γ) h)
  obtain ⟨r,hu,hs⟩ := two_densities ha hb hn R
  refine ⟨r,hu,fun C ρ hp => ?_⟩
  have he := hs ρ hp R.load
  rw [read_iff] at he
  have hb' : (receiver R ρ hp).p = o.p := hr
  rw [matched_criterion ha hb hg hb' C,unmatched_criterion ha hb hg hb' C,
    ne_eq,matching_density R o hp,he]
  refine ⟨Iff.rfl,and_congr_right (fun _ => ?_)⟩
  have hq : r ≠ required R o.d o.piston := by linarith only [hu.1,hu.2]
  exact ⟨fun h => h.2.resolve_left h.1,fun h => ⟨h.symm ▸ hq,.inr h⟩⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.matched_criterion
#print axioms Kasumi.Impact.Entropic.unmatched_criterion
#print axioms Kasumi.Impact.Entropic.density_spectrum
