import ImpactPackage
import ImpactSolution

/-! Non-vacuity of the full five-positive family. -/
noncomputable section
namespace Kasumi.Impact
open Coupled

def upstreamMach (S : Stack) (z : X) :=
  FrontHeat.mach S.gas.a.g (S.gas.a.state 0 ((S.air.v z) 2))

def target (S : Stack) (M N Ω ε t : ℝ) :=
  S.gas.s / S.gas.a.c = N ∧
  (∀ z, |upstreamMach S z-M| < ε) ∧
  (∀ z : X, z 1 = S.gas.s * z 0 →
    Pulse.curl₂ S.incident z = S.gas.a.r S.gas.d * Pulse.curl₂ S.air z) ∧
  (∀ z : X, z 1 = S.gas.s * z 0 → z 0 = t →
    upstreamMach S z = M ∧ Pulse.curl₂ S.air z = Ω ∧
    Pulse.curl₂ S.incident z = S.gas.a.r S.gas.d * Ω ∧
    (Ω ≠ 0 → |Pulse.curl₂ S.air z| < |Pulse.curl₂ S.incident z|))

theorem signal_up (S : Stack) :
    S.air = Pulse.branch S.gas.a 0 (Pulse.pulse S.f 1 0 0) := by
  unfold Stack.air Incident.incoming
  congr 1
  funext z
  simp [signal,Pulse.pulse]

theorem signal_down (S : Stack) :
    S.incident = Pulse.branch S.gas.post S.gas.v
      (Pulse.pulse S.f (S.gas.a.r S.gas.d) S.gas.v 0) := by
  unfold Stack.incident Incident.before
  congr 1
  funext z
  simp [signal,Stack.gasSignal,Incident.amplify,amplify,Pulse.pulse]

theorem incoming_target (a : Fluid) {M N ε : ℝ} (hM : 0 ≤ M) (hN : 1 < N)
    (hε : 0 < ε) (Ω t : ℝ) :
    ∃ g : Incident, ∃ f : ℝ → ℝ, g.a = a ∧ ContDiff ℝ 2 f ∧
      ∀ S : Stack, S.gas = g → S.f = f → target S M N Ω ε t := by
  obtain ⟨q,hq,f,hn,hf,_,_,u,v,m⟩ := Pulse.realize a hM hN hε 0 t Ω
  refine ⟨⟨a,q,hq⟩,f,rfl,hf,fun S hg hs => ?_⟩
  simp only [target,upstreamMach,signal_up,signal_down,hg,hs]
  refine ⟨hn,fun z => (u z).1,fun z hx => ?_,fun z hx ht => ?_⟩
  · exact (v z (by rw [add_zero]; exact hx)).2.2
  exact m z (by rw [add_zero]; exact hx) ht

theorem realize_five (a : Fluid) (hp : 0 ≤ a.p)
    (A : StiffPhase.EOS) (ha : 0 < a.p + A.pInf)
    (d : Film.Setup) {M N ε k m depth gap e : ℝ}
    (hM : 0 ≤ M) (hN : 1 < N) (hε : 0 < ε) (hk : 0 < k) (hm : 0 < m)
    (hd : 0 < depth) (hc : 0 < gap) (he : 0 < e) (Ω : ℝ) {t : ℝ}
    (hs : d.start < t) (ht : t < 0) :
    ∃ S : Stack, ∃ w : Window S,
      S.gas.a = a ∧ S.liquid.g = A ∧ S.depth = depth ∧
      S.liquid.Z S.gas.d = k*S.gas.Z ∧ Solid.impedance S.solid = m*S.water.Z ∧
      S.solid.c = S.speed + gap ∧ S.solid.e = e ∧
      w.start = d.start ∧ w.finish = S.back ∧
      S.Oriented ∧ target S M N Ω ε t ∧
      (∀ z : X, z 1 = S.gas.s*t → z 0 = t → 0 < z 2 → z 2 < 1 → 0 < z 3 → z 3 < 1 →
        w.inside z) ∧
      Balance.Closed (Solution.ledger d w) ∧ ∀ i, 0 < Balance.heats (Solution.ledger d w) i := by
  obtain ⟨g,f,hg,hf,p⟩ := incoming_target a hM hN hε Ω t
  obtain ⟨S,hs₁,hs₂,ds,ga,kl,ms,vc,ve,ho⟩ :=
    select g (by rw [hg]; exact hp) A (by rw [hg]; exact ha) f hf hk hm hd hc he
  let w := enclosure S (hs.trans ht) S.delay (.inl le_rfl) 1 zero_le_one
  refine ⟨S,w,by rw [hs₁,hg],ga,ds,by rw [hs₁]; exact kl,ms,vc,ve,rfl,rfl,ho,p S hs₁ hs₂,
    ?_,Solution.five d w ho,Solution.strictly_positive d w ho⟩
  intro z hx h₀ hy hy' hz hz'
  rw [Window.inside,h₀,hx]
  refine ⟨hs,ht.trans (S.time_pos.trans w.late),w.initial.trans_lt
    (mul_lt_mul_of_pos_left hs S.gas.speed_pos),?_,hy,hy',hz,hz'⟩
  exact (mul_neg_of_pos_of_neg S.gas.speed_pos ht).trans (S.deep.trans w.right_gt)

end Kasumi.Impact
#print axioms Kasumi.Impact.signal_up
#print axioms Kasumi.Impact.signal_down
#print axioms Kasumi.Impact.incoming_target
#print axioms Kasumi.Impact.realize_five
