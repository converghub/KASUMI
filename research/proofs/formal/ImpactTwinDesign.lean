import ImpactTwinWindow

/-! Construction from the prescribed receiver. All second-interface
impedance ratios and positive orientation margins are attainable with
the same pair of gases and the same liquid. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b R : Fluid} {S T : Stack} {m gap e depth : ℝ}

theorem pair_on (S : Stack) (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hs : S.gas = incident o a) (hn : S.liquid.load.Z o.d ≠ o.Z)
    (hx : (incident o a).star S.liquid.load = (incident o b).star S.liquid.load) :
    ∃ T : Stack, Twin o a b S T := by
  have hp := S.fluid_base
  rw [hs] at hp
  let T := { S with
    gas := incident o b
    fluid_base := hb.pressure.trans (ha.pressure.symm.trans hp) }
  have hw : S.water = T.water := by
    rw [Stack.water,hs]
    exact incident_eq rfl hx
  exact ⟨T,⟨rfl,rfl,rfl,hw⟩,hs,rfl,ha,hb,hg,hn,rfl,rfl⟩

theorem for_solid (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hr : R.p = o.p) (hn : R.load.Z o.d ≠ o.Z)
    (hx : (incident o a).star R.load = (incident o b).star R.load)
    (M : Solid.Material) (hM : M.p = o.p) (hd : 0 < depth)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg' : ContDiff ℝ 2 g) :
    ∃ S T : Stack, Twin o a b S T ∧ S.liquid = R ∧ S.solid = M ∧ S.depth = depth ∧
      S.f = f ∧ S.g = g ∧ (S.Oriented ↔ ((incident o a).transmit R).velocity (Solid.load M) < M.c) := by
  let S : Stack := ⟨incident o a,R,M,depth,hd,ha.pressure.trans hr.symm,
    hr.trans hM.symm,f,g,hf,hg'⟩
  obtain ⟨T,h⟩ := pair_on S ha hb hg rfl hn hx
  exact ⟨S,T,h,rfl,rfl,rfl,rfl,rfl,Iff.rfl⟩

theorem solid_choice (o : Shot) (i : Incident) (hm : 0 < m) (hc : 0 < gap) (he : 0 < e) :
    ∃ M : Solid.Material, M.p = o.p ∧ Solid.impedance M = m*i.Z ∧
      M.c = i.velocity (Solid.load M) + gap ∧ M.e = e := by
  let Z := m*i.Z
  have hz : 0 < Z := mul_pos hm i.Z_pos
  let L : Load := ⟨Z^2,0,pow_pos hz _,le_rfl⟩
  let c := i.velocity L + gap
  have hp : 0 < c := add_pos (i.positive L) hc
  let M : Solid.Material := ⟨Z/c,c,o.p,e,div_pos hz hp,hp,o.pressure,he⟩
  have hZ : Solid.impedance M = Z := div_mul_cancel₀ _ hp.ne'
  have hl : Solid.load M = L := by
    unfold Solid.load
    simp only [hZ]
    rfl
  exact ⟨M,rfl,hZ,by rw [hl],rfl⟩

structure Tuned (S : Stack) (m gap e : ℝ) : Prop where
  ratio : Solid.impedance S.solid = m*S.water.Z
  margin : S.solid.c = S.speed + gap
  energy : S.solid.e = e

namespace Tuned

theorem shared (h : Tuned S m gap e) (p : Common S T) : Tuned T m gap e := by
  obtain ⟨hz,hc,he⟩ := h
  rw [p.solid,p.water] at hz
  rw [p.solid,p.speed] at hc
  rw [p.solid] at he
  exact ⟨hz,hc,he⟩

theorem oriented (h : Tuned S m gap e) (hc : 0 < gap) : S.Oriented := by
  rw [Stack.Oriented,h.margin]
  exact lt_add_of_pos_right _ hc

theorem regime (h : Tuned S m gap e) :
    (S.water.delta S.load < 0 ↔ m < 1) ∧
    (S.water.delta S.load = 0 ↔ m = 1) ∧ (0 < S.water.delta S.load ↔ 1 < m) :=
  solid_regime S h.ratio

end Tuned

theorem tuned_pair (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hr : R.p = o.p) (hn : R.load.Z o.d ≠ o.Z)
    (hx : (incident o a).star R.load = (incident o b).star R.load)
    (hm : 0 < m) (hc : 0 < gap) (he : 0 < e) (hd : 0 < depth)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg' : ContDiff ℝ 2 g) :
    ∃ S T : Stack, Twin o a b S T ∧ S.liquid = R ∧ S.depth = depth ∧
      S.f = f ∧ S.g = g ∧ Tuned S m gap e ∧ Tuned T m gap e ∧ S.Oriented ∧ T.Oriented := by
  obtain ⟨M,hM,hZ,hm',he'⟩ := solid_choice o ((incident o a).transmit R) hm hc he
  obtain ⟨S,T,p,hR,hA,hD,hF,hG,_⟩ := for_solid ha hb hg hr hn hx M hM hd f g hf hg'
  have hs : Tuned S m gap e := by
    constructor
    · rw [Stack.water,p.gas,hR,hA,hZ]
    · rw [Stack.speed,Stack.load,Stack.water,p.gas,hR,hA,hm']
    rw [hA,he']
  exact ⟨S,T,p,hR,hD,hF,hG,hs,hs.shared p.common,hs.oriented hc,
    p.common.oriented.mp (hs.oriented hc)⟩

structure Receiver (o : Shot) (a b : Fluid) (A : StiffPhase.EOS) (R : Fluid) : Prop where
  base : R.p = o.p
  eos : R.g = A
  mismatch : R.load.Z o.d ≠ o.Z
  crossing : (incident o a).star R.load = (incident o b).star R.load

theorem unique_receiver (ha : Fits o a) (hb : Fits o b) (hne : a ≠ b) (hp : 0 < o.p)
    (A : StiffPhase.EOS) : ∃! R : Fluid, Receiver o a b A R := by
  let L : Fluid := ⟨A,1,o.p,zero_lt_one,add_pos_of_pos_of_nonneg hp A.stiff⟩
  obtain ⟨t,ht,h⟩ := two_densities ha hb hne L
  have hn : t ≠ required L o.d o.piston := by linarith only [ht.1,ht.2]
  have hf : (receiver L t ht.1).load.Z o.d ≠ o.Z :=
    mt (matching_density L o ht.1).mp hn
  have hc := (h t ht.1 L.load).mpr (.inr rfl)
  refine ⟨receiver L t ht.1,⟨rfl,rfl,hf,(read_iff _ _ _ _ _).mp hc⟩,?_⟩
  intro R hr
  have he : receiver L R.ρ R.density = R :=
    material_ext (congrArg StiffPhase.EOS.γ hr.eos.symm) (congrArg StiffPhase.EOS.pInf hr.eos.symm)
      (congrArg StiffPhase.EOS.q hr.eos.symm) (congrArg StiffPhase.EOS.cv hr.eos.symm)
      rfl hr.base.symm
  have hx := hr.crossing
  have hm := hr.mismatch
  have hk : read o a (receiver L R.ρ R.density) L.load =
      read o b (receiver L R.ρ R.density) L.load := by
    rw [he]
    exact (read_iff _ _ _ _ _).mpr hx
  have hy : R.ρ ≠ required L o.d o.piston := by
    intro hy
    have eq := (matching_density L o R.density).mpr hy
    rw [he] at eq
    exact hm eq
  have ht' := ((h R.ρ R.density L.load).mp hk).resolve_left hy
  exact material_ext (congrArg StiffPhase.EOS.γ hr.eos) (congrArg StiffPhase.EOS.pInf hr.eos)
    (congrArg StiffPhase.EOS.q hr.eos) (congrArg StiffPhase.EOS.cv hr.eos) ht' hr.base

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.pair_on
#print axioms Kasumi.Impact.Echo.for_solid
#print axioms Kasumi.Impact.Echo.solid_choice
#print axioms Kasumi.Impact.Echo.Tuned.shared
#print axioms Kasumi.Impact.Echo.Tuned.oriented
#print axioms Kasumi.Impact.Echo.Tuned.regime
#print axioms Kasumi.Impact.Echo.tuned_pair
#print axioms Kasumi.Impact.Echo.unique_receiver
