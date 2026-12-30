import ImpactTwinFilm
import ImpactTwinDesign

/-! Given one admissible solid, the common observation time may be
chosen freely up to the first return and indefinitely at exact match.
Alternatively the experimenter may choose the impedance ratio, energy
and orientation margin independently. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film

variable {o : Shot} {a b R : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {A : StiffPhase.EOS}

namespace Twin

theorem available (p : Twin o a b S T) (d : Setup) (h : S.Oriented)
    {start finish : ℝ} (ht : d.start ≤ start) (hs : start < 0)
    (he : S.arrive < finish) (hk : S.Safe finish) :
    ∃ u : Window S, ∃ v : Window T, PairedFilm d o a b u v ∧
      u.start = start ∧ u.finish = finish ∧ v.start = start ∧ v.finish = finish := by
  obtain ⟨u,v,w,h₁,h₂,_⟩ := p.common.windows hs he hk
  exact ⟨u,v,p.film w d h (ht.trans_eq h₁.symm),h₁,h₂,w.start.symm.trans h₁,
    w.finish.symm.trans h₂⟩

theorem full (p : Twin o a b S T) (d : Setup) (h : S.Oriented) (ht : d.start < 0) :
    ∃ u : Window S, ∃ v : Window T, PairedFilm d o a b u v ∧
      u.start = d.start ∧ u.finish = S.back ∧ v.start = d.start ∧ v.finish = T.back := by
  obtain ⟨u,v,q,h₁,h₂,h₃,h₄⟩ := p.available d h le_rfl ht S.delay (.inl le_rfl)
  exact ⟨u,v,q,h₁,h₂,h₃,h₄.trans p.common.back⟩

theorem indefinite (p : Twin o a b S T) (d : Setup) (h : S.Oriented) (ht : d.start < 0)
    (hn : S.water.delta S.load = 0) {finish : ℝ} (he : S.arrive < finish) :
    ∃ u : Window S, ∃ v : Window T, PairedFilm d o a b u v ∧
      u.start = d.start ∧ u.finish = finish ∧ v.start = d.start ∧ v.finish = finish :=
  p.available d h le_rfl ht he (.inr hn)

end Twin

theorem prescribed_solid (d : Setup) (ht : d.start < 0)
    (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hr : R.p = o.p) (hn : R.load.Z o.d ≠ o.Z)
    (hx : (incident o a).star R.load = (incident o b).star R.load)
    (M : Solid.Material) (hM : M.p = o.p)
    (ho : ((incident o a).transmit R).velocity (Solid.load M) < M.c)
    {depth : ℝ} (hd : 0 < depth) (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg' : ContDiff ℝ 2 g) :
    ∃ S T : Stack, ∃ u : Window S, ∃ v : Window T, PairedFilm d o a b u v ∧
      S.liquid = R ∧ S.solid = M ∧ S.depth = depth ∧ S.f = f ∧ S.g = g ∧
      u.start = d.start ∧ u.finish = S.back ∧ v.start = d.start ∧ v.finish = T.back := by
  obtain ⟨S,T,p,hR,hA,hD,hF,hG,h⟩ := for_solid ha hb hg hr hn hx M hM hd f g hf hg'
  obtain ⟨u,v,q,hq⟩ := p.full d (h.mpr ho) ht
  exact ⟨S,T,u,v,q,hR,hA,hD,hF,hG,hq⟩

structure Controls where
  d : Setup
  ratio : ℝ
  margin : ℝ
  energy : ℝ
  depth : ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  early : d.start < 0
  impedance : 0 < ratio
  oriented : 0 < margin
  warm : 0 < energy
  deep : 0 < depth
  smooth_f : ContDiff ℝ 2 f
  smooth_g : ContDiff ℝ 2 g

def Realized (C : Controls) (A : StiffPhase.EOS) (o : Shot) (a b R : Fluid) :=
  ∃ S T : Stack, ∃ u : Window S, ∃ v : Window T, PairedFilm C.d o a b u v ∧
    S.liquid = R ∧ S.liquid.g = A ∧ S.depth = C.depth ∧ S.f = C.f ∧ S.g = C.g ∧
    Tuned S C.ratio C.margin C.energy ∧ Tuned T C.ratio C.margin C.energy ∧
    u.start = C.d.start ∧ u.finish = S.back ∧ v.start = C.d.start ∧ v.finish = T.back

variable {C : Controls}

namespace Realized

theorem identifies (q : Realized C A o a b R) :
    Fits o a ∧ Fits o b ∧ a.g.γ < b.g.γ ∧ Receiver o a b A R := by
  obtain ⟨S,T,u,v,h,hR,hA,_⟩ := q
  have p := h.twin
  have hp := S.fluid_base
  rw [p.gas] at hp
  rw [←hR]
  exact ⟨p.first,p.second,p.order,hp.symm.trans p.first.pressure,hA,p.mismatch,p.crossing⟩

theorem regimes (q : Realized C A o a b R) :
    ∃ S T : Stack, ∃ u : Window S, ∃ v : Window T, PairedFilm C.d o a b u v ∧
      S.liquid = R ∧ (S.water.delta S.load < 0 ↔ C.ratio < 1) ∧
      (S.water.delta S.load = 0 ↔ C.ratio = 1) ∧ (0 < S.water.delta S.load ↔ 1 < C.ratio) := by
  obtain ⟨S,T,u,v,h,hR,_,_,_,_,hs,_⟩ := q
  exact ⟨S,T,u,v,h,hR,hs.regime⟩

end Realized

theorem realized_iff (C : Controls) :
    Realized C A o a b R ↔ Fits o a ∧ Fits o b ∧ a.g.γ < b.g.γ ∧ Receiver o a b A R := by
  refine ⟨Realized.identifies,?_⟩
  rintro ⟨ha,hb,hg,r⟩
  obtain ⟨S,T,p,hR,hD,hF,hG,hs,ht,ho,_⟩ := tuned_pair ha hb hg r.base r.mismatch r.crossing
    C.impedance C.oriented C.warm C.deep C.f C.g C.smooth_f C.smooth_g
  obtain ⟨u,v,q,hw⟩ := p.full C.d ho C.early
  exact ⟨S,T,u,v,q,hR,by rw [hR,r.eos],hD,hF,hG,hs,ht,hw⟩

theorem fixed_pair (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hp : 0 < o.p) (A : StiffPhase.EOS) :
    ∃! R : Fluid, Receiver o a b A R ∧ ∀ C : Controls, Realized C A o a b R := by
  have hn : a ≠ b := fun h => hg.ne (congrArg (fun x : Fluid => x.g.γ) h)
  obtain ⟨R,hR,hu⟩ := unique_receiver ha hb hn hp A
  exact ⟨R,⟨hR,fun C => (realized_iff C).mpr ⟨ha,hb,hg,hR⟩⟩,fun Q h => hu Q h.1⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.Twin.available
#print axioms Kasumi.Impact.Echo.Twin.full
#print axioms Kasumi.Impact.Echo.Twin.indefinite
#print axioms Kasumi.Impact.Echo.prescribed_solid
#print axioms Kasumi.Impact.Echo.Realized.identifies
#print axioms Kasumi.Impact.Echo.Realized.regimes
#print axioms Kasumi.Impact.Echo.realized_iff
#print axioms Kasumi.Impact.Echo.fixed_pair
