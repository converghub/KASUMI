import ImpactEntropicInference
import ImpactEntropicReceivers
import ImpactEntropicVortex

/-! An impossibility result for multiplicative recovery on the
full fitted family. Both runs use the same tangential profile,
chosen to realize a signed vorticity and a laboratory Mach on the
first run. Their shock Mach numbers need not be close. The profile
replaces C.f, with all other controls fixed. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Film Echo Set

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {δ N K M ε Ω t g ρ θ d r : ℝ}

theorem inside_shock (ha : Fits o a) (hs : S.gas = incident o a)
    (ht : u.start < t) (he : t < 0) :
    u.inside ![t,o.speed*t,1/2,1/2] := by
  have hx : S.gas.s = o.speed := (congrArg Incident.s hs).trans ha.s
  have hh : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  rw [←hx]
  exact ⟨ht,he.trans (S.time_pos.trans u.late),
    u.initial.trans_lt (mul_lt_mul_of_pos_left ht S.gas.speed_pos),
    (mul_neg_of_pos_of_neg S.gas.speed_pos he).trans (S.deep.trans u.right_gt),hh.1,hh.2,hh⟩

structure Witness (C : Controls) (A : StiffPhase.EOS) (o : Shot) (a b : Fluid)
    (δ N K M ε Ω t : ℝ) {S T : Stack} (u : Window S) (v : Window T) : Prop where
  shocks : Split o a b δ N (K^2)
  common : Aligned C.d o a b u v
  lost : Hidden C.d u v
  liquid : S.liquid.g = A
  tuned : S.liquid.load.Z o.d = o.Z
  solid : Tuned S C.ratio C.margin C.energy
  depth : S.depth = C.depth
  rest : S.g = C.g
  start : u.start = C.d.start
  finish : u.finish = S.back
  weak_target : target S M (normal o a) Ω ε t
  strong_target : target T (M*a.c/b.c) (normal o b) Ω ε t
  first_point : u.inside ![t,o.speed*t,1/2,1/2]
  second_point : v.inside ![t,o.speed*t,1/2,1/2]
  record : Film.record C.d u = Film.record C.d v
  observations : data o C.d u = data o C.d v
  positive : 0 < Solution.heating C.d u (early u) 0
  ratio : K^2*Solution.heating C.d u (early u) 0 < Solution.heating C.d v (early u) 0
  impossible : ∀ Q : Datum → ℝ, ¬ (good Q K o C.d u ∧ good Q K o C.d v)

theorem witness (C : Controls) (A : StiffPhase.EOS) (hs : Split o a b δ N (K^2))
    (hk : 1 ≤ K) (hm : 0 ≤ M) (he : 0 < ε) (Ω : ℝ) (ht : t ∈ Ioo C.d.start 0) :
    ∃ S T : Stack, ∃ u : Window S, ∃ v : Window T, Witness C A o a b δ N K M ε Ω t u v := by
  obtain ⟨f,hf,hS,hT,_⟩ := laboratory_mach hs.first hs.second hs.order hm he Ω t
  let D := { C with f := f, smooth_f := hf }
  obtain ⟨R,_,hR,_,h⟩ :=
    (both_receivers hs.first hs.second hs.order hs.production hs.positive A).1
  obtain ⟨S,T,u,v,q,h₀,hr,hz,h₁,_,h₂⟩ := h D
  obtain ⟨h₃,hd,hF,hg,hu,hv⟩ := h₁
  have hU := inside_shock hs.first q.gas (u := u) (hu.trans_lt ht.1) ht.2
  have hp := early_ratio q hs.heat
  exact ⟨S,T,u,v,hs,q,h₀,hr.symm ▸ hR,hz,h₃,hd,hg,hu,hv,hS S q.gas hF,
    hT T q.other (q.signal.symm.trans hF),hU,(q.shared.inside _).mp hU,h₂,
    data_equal q h₀ h₂,hp.1,hp.2,no_common_estimate q h₀ h₂ hk hs⟩

theorem unbounded_hidden (C : Controls) (A : StiffPhase.EOS) (hg : 1 < g)
    (hδ : 0 < δ) (N : ℝ) (hk : 1 ≤ K) (hm : 0 ≤ M) (he : 0 < ε) (Ω : ℝ)
    (ht : t ∈ Ioo C.d.start 0) (hρ : 0 < ρ) (hθ : 0 < θ) (hd : 0 < d) (e : ℝ)
    (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ o : Shot, ∃ a b : Fluid, o.ρ = ρ ∧ o.θ = θ ∧ o.d = d ∧ o.e = e ∧ a.g.γ = g ∧
      o.p = r*baseCap d b.g.γ (halfWidth o) ∧ b.g.pInf = (1-r)*baseCap d b.g.γ (halfWidth o) ∧
      (∃ S T : Stack, ∃ u : Window S, ∃ v : Window T, Witness C A o a b δ N K M ε Ω t u v) ∧
      (∃! R : Fluid, Receiver o a b A R ∧ ∀ D, unmatched D o a b R) := by
  obtain ⟨o,a,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hs⟩ := extreme_pair hg hδ N (K^2) hρ hθ hd e hr
  exact ⟨o,a,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,witness C A hs hk hm he Ω ht,
    (both_receivers hs.first hs.second hs.order hs.production hs.positive A).2⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.inside_shock
#print axioms Kasumi.Impact.Entropic.witness
#print axioms Kasumi.Impact.Entropic.unbounded_hidden
