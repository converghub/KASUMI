import ImpactEntropicReading
import ImpactTwinRun

/-! Two forms of simultaneous blindness at the crossover.
One receiver also hides the entire masked film. The other has
an observable rarefaction yet hides both arrival and entropy.
The second interface is independently tunable in both cases. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Film Echo

variable {o : Shot} {a b R : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {d : Setup} {A : StiffPhase.EOS}

structure Hidden (d : Setup) {S T : Stack} (u : Window S) (v : Window T) : Prop where
  first : Laws d u
  second : Laws d v
  arrive : S.arrive = T.arrive
  all_entries : Solution.production d u = Solution.production d v
  weak : ∀ ψ : Bool → Scalar, (∀ j, ContDiff ℝ 1 (ψ j)) → Joined ψ → OuterZero u ψ →
    weakReading d ψ S u = weakReading d ψ T v
  four : ∀ ψ i, i ≠ 0 → Solution.heating d u ψ i = Solution.heating d v ψ i
  probe_gap : Solution.heating d u (probe u) 0 < Solution.heating d v (probe v) 0
  gap : (Solution.ledger d u).front < (Solution.ledger d v).front

theorem hidden (q : Aligned d o a b u v) (he : S.arrive = T.arrive)
    (hg : a.g.γ < b.g.γ) (hp : a.production o.d = b.production o.d) : Hidden d u v := by
  have hx := (production_order q.first q.second hg).2.1.mp hp
  obtain ⟨h,hw,ht,hr⟩ := critical_loss q he hg hx
  exact ⟨laws d u q.oriented q.thermal,laws d v q.stable (q.thermal.trans_eq q.shared.start),
    he,h,(weak_equivalent q he).mpr h,hw,ht,hr⟩

def onControls (C : Controls) (S : Stack) (u : Window S) :=
  Tuned S C.ratio C.margin C.energy ∧ S.depth = C.depth ∧ S.f = C.f ∧ S.g = C.g ∧
  u.start = C.d.start ∧ u.finish = S.back

def matched (C : Controls) (o : Shot) (a b R : Fluid) :=
  ∃ S T : Stack, ∃ u : Window S, ∃ v : Window T,
    Aligned C.d o a b u v ∧ Hidden C.d u v ∧
    S.liquid = R ∧ S.liquid.load.Z o.d = o.Z ∧
    onControls C S u ∧ onControls C T v ∧ record C.d u = record C.d v

def unmatched (C : Controls) (o : Shot) (a b R : Fluid) :=
  ∃ S T : Stack, ∃ u : Window S, ∃ v : Window T,
    PairedFilm C.d o a b u v ∧ Hidden C.d u v ∧
    S.liquid = R ∧ S.liquid.load.Z o.d ≠ o.Z ∧
    onControls C S u ∧ onControls C T v ∧ record C.d u ≠ record C.d v

theorem matched_run (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (he : a.production o.d = b.production o.d) (hr : R.p = o.p) (hz : R.Z o.d = o.Z)
    (C : Controls) : matched C o a b R := by
  let i : Incident := ⟨R,o.d,o.rise⟩
  obtain ⟨M,hm,hZ,hc,hw⟩ := solid_choice o i C.impedance C.oriented C.warm
  let B : Bench o := ⟨R,M,C.depth,C.deep,hr,hr.trans hm.symm,hz,
    C.f,C.g,C.smooth_f,C.smooth_g⟩
  have h₀ : B.front < B.solid.c := by
    change i.velocity (Solid.load M) < M.c
    rw [hc]
    exact lt_add_of_pos_right _ C.oriented
  let E := study h₀ C.early B.delay (.inl le_rfl) 1 zero_le_one
  have q := from_bench ha hb E (show C.d.start ≤ E.start from le_rfl)
  have eq := (B.time ha).trans (B.time hb).symm
  have same (f : Fluid) (hf : Fits o f) : onControls C (B.data hf) (E.run hf) := by
    refine ⟨⟨?_,?_,hw⟩,rfl,rfl,rfl,rfl,(B.back hf).symm⟩
    · rw [B.transmission]
      exact hZ
    rw [B.speed]
    exact hc
  have h₁ : (B.data ha).liquid.load.Z o.d = o.Z := by
    rw [Fluid.load_Z]
    exact hz
  exact ⟨_,_,_,_,q,hidden q eq hg he,rfl,h₁,same _ ha,same _ hb,q.matched_capture h₁⟩

theorem unmatched_run (C : Controls) (q : Realized C A o a b R)
    (he : a.production o.d = b.production o.d) : unmatched C o a b R := by
  obtain ⟨S,T,u,v,h,hR,_,hd,hf,hs,h₁,h₂,hu,hw,hv,hx⟩ := q
  have k := h.twin
  exact ⟨S,T,u,v,h,hidden h.aligned h.observed.arrive k.order he,hR,k.mismatch,
    ⟨h₁,hd,hf,hs,hu,hw⟩,⟨h₂,k.common.depth.symm.trans hd,k.signal.symm.trans hf,
      k.rest.symm.trans hs,hv,hx⟩,h.observed.separated⟩

theorem both_receivers (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (he : a.production o.d = b.production o.d) (hp : 0 < o.p) (A : StiffPhase.EOS) :
    (∃ R : Fluid, R.p = o.p ∧ R.g = A ∧ R.Z o.d = o.Z ∧ ∀ C, matched C o a b R) ∧
    (∃! R : Fluid, Receiver o a b A R ∧ ∀ C, unmatched C o a b R) := by
  have hA := add_pos_of_pos_of_nonneg hp A.stiff
  have hz := tuned_impedance A hA o.rise o.Z_pos
  refine ⟨⟨_,rfl,rfl,hz,matched_run ha hb hg he rfl hz⟩,?_⟩
  obtain ⟨R,⟨hr,h⟩,_⟩ := fixed_pair ha hb hg hp A
  have hn : a ≠ b := fun e => hg.ne (congrArg (fun f : Fluid => f.g.γ) e)
  refine ⟨R,⟨hr,fun C => unmatched_run C (h C) he⟩,fun U hu => ?_⟩
  exact (unique_receiver ha hb hn hp A).unique hu.1 hr

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.hidden
#print axioms Kasumi.Impact.Entropic.matched_run
#print axioms Kasumi.Impact.Entropic.unmatched_run
#print axioms Kasumi.Impact.Entropic.both_receivers
