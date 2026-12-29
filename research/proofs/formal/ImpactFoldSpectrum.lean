import ImpactFoldPair
import ImpactEchoRange

/-! A fixed shot. For the same measured pressure and the same
receiving equation of state, changing only the receiving density can
give no solution, one ill-conditioned solution, or two distinct ones.
The sharp range of such pressures over shots is exactly (0,d/4). -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def criticalSet (o : Shot) :=
  {x | ∃ b : Fluid, ∃ hb : Fits o b, b.g.γ < o.G ∧ critical hb = x}

def onlyPair (o : Shot) (L : Load) (x : ℝ) :=
  ∃ a b : Fluid, Fits o a ∧ Fits o b ∧ a.heat o.d < b.heat o.d ∧
    ∀ c, Fits o c → (signal o L c = x ↔ c = a ∨ c = b)

variable {o : Shot} {a b c : Fluid} {R : Fluid} {x v : ℝ}

theorem spectrum (o : Shot) : criticalSet o ⊆ Ioo 0 (o.d/4) := by
  rintro _ ⟨b,hb,_,rfl⟩
  exact critical_location hb

theorem pair_at (L : Load) (hx : 0 < x) (hd : x < o.d) (h : TwoLaws o x v)
    (he : L.v x = v) : onlyPair o L x := by
  obtain ⟨a,b,ha,hb,hg,hl,hr⟩ := h
  have a₁ : signal o L a = x := (transmitted L hx.le).mpr (he.trans hl.symm)
  have b₁ : signal o L b = x := (transmitted L hx.le).mpr (he.trans hr.symm)
  have hs : L.Z o.d < o.Z := by
    apply lt_of_not_ge
    intro hn
    exact not_le.mpr hd (((incident o a).reflect L).mpr (ha.Z.le.trans hn) |>.trans_eq a₁)
  have hh := ha.heat_strict hb hg
  refine ⟨a,b,ha,hb,hh,?_⟩
  intro c hc
  constructor
  · intro e
    rcases no_third (signal_valley hs) hc ha hb (e.trans a₁.symm) (e.trans b₁.symm) with p|p|p
    · exact .inl p
    · exact .inr p
    exact (hh.ne ((ha.heat_iff hb).mpr p)).elim
  rintro (rfl|rfl)
  · exact a₁
  exact b₁

theorem select_pair (R : Fluid) (hx : 0 < x) (hd : x < o.d) (h : TwoLaws o x v) :
    ∃ ρ : ℝ, ∃ hr : 0 < ρ, onlyPair o (receiver R ρ hr).load x := by
  obtain ⟨a,b,ha,hb,hg,hl,hr⟩ := h
  have hv := ((piston_pos o).trans_le (reduces ha hx.le hd.le)).trans_eq hl
  have ht := required_pos R hx hv
  let L := (receiver R (required R x v) ht).load
  have he : L.v x = v := (loading R hx hv ht).mpr rfl
  exact ⟨_,ht,pair_at L hx hd ⟨a,b,ha,hb,hg,hl,hr⟩ he⟩

theorem fixed_receiver_eos (R : Fluid) (hx : 0 < x) (hd : x < o.d) :
    (∃ ρ : ℝ, ∃ hr : 0 < ρ, onlyPair o (receiver R ρ hr).load x) ↔ x ∈ criticalSet o := by
  constructor
  · rintro ⟨ρ,hr,a,b,ha,hb,hh,h⟩
    have eqn₁ := (transmitted _ hx.le).mp ((h a ha).mpr (Or.inl rfl))
    have eqn₂ := (transmitted _ hx.le).mp ((h b hb).mpr (Or.inr rfl))
    have hg : a.g.γ < b.g.γ := by
      rcases lt_trichotomy a.g.γ b.g.γ with e|e|e
      · exact e
      · exact (hh.ne ((ha.heat_iff hb).mpr (ha.unique hb e))).elim
      exact (hh.asymm (hb.heat_strict ha e)).elim
    exact (fold_iff hx.le hd).mp ⟨_,a,b,ha,hb,hg,eqn₁.symm,eqn₂.symm⟩
  intro h
  obtain ⟨v,hv⟩ := (fold_iff hx.le hd).mpr h
  exact select_pair R hx hd hv

theorem smaller (R : Fluid) (hx : 0 < x) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r < s) :
    (receiver R s hs).load.v x < (receiver R r hr).load.v x := by
  rw [Fluid.load_v,Fluid.load_v]
  apply div_lt_div_of_pos_left hx ((receiver R r hr).Z_pos hx.le)
  change Real.sqrt (r*R.K x) < Real.sqrt (s*R.K x)
  exact Real.sqrt_lt_sqrt (mul_pos hr (R.K_pos hx.le)).le
    (mul_lt_mul_of_pos_right h (R.K_pos hx.le))

theorem split_density (R : Fluid) (h : x ∈ criticalSet o) :
    ∃ a : Fluid, ∃ ha : Fits o a, ∃ r s : ℝ, 0 < r ∧ ∃ hs : 0 < s,
      r < s ∧ signal o (receiver R s hs).load a = x ∧ x = critical ha ∧
      (∀ ρ, ∀ hp : 0 < ρ, s < ρ → ∀ b, Fits o b → signal o (receiver R ρ hp).load b ≠ x) ∧
      (∀ ρ, ∀ hp : 0 < ρ, ρ ∈ Ico r s → onlyPair o (receiver R ρ hp).load x) := by
  have hx := (spectrum o h).1
  have hd : x < o.d := (spectrum o h).2.trans (by linarith [o.rise])
  obtain ⟨a,ha,hg,eqn⟩ := h
  obtain ⟨V,hV,hp⟩ := split_fold ha hg eqn
  have hv := (piston_pos o).trans_le (reduces ha hx.le hd.le)
  let r := required R x V
  let s := required R x (response o a x)
  have hr : 0 < r := required_pos R hx (hv.trans hV)
  have hs : 0 < s := required_pos R hx hv
  have lo : (receiver R r hr).load.v x = V := (loading R hx (hv.trans hV) hr).mpr rfl
  have hi : (receiver R s hs).load.v x = response o a x := (loading R hx hv hs).mpr rfl
  have lt : r < s := by
    rcases lt_trichotomy r s with e|e|e
    · exact e
    · have k : (receiver R r hr).load.v x = (receiver R s hs).load.v x := by
        simp only [Fluid.load_v,Fluid.v,Fluid.Z,receiver,e]
      exact (hV.ne (hi.symm.trans (k.symm.trans lo))).elim
    have hh := smaller R hx hs hr e
    rw [lo,hi] at hh
    exact (hV.asymm hh).elim
  refine ⟨a,ha,r,s,hr,hs,lt,(transmitted _ hx.le).mpr hi,eqn.symm,?_,?_⟩
  · intro ρ hρ hl b hb he
    have he' := (transmitted _ hx.le).mp he
    have k := he'.symm.trans_lt ((smaller R hx hs hρ hl).trans_eq hi)
    by_cases e : b = a
    · rw [e] at k; exact (lt_irrefl _ k)
    exact (critical_strict ha hb eqn e).asymm k
  intro ρ hρ hu
  have k : (receiver R ρ hρ).load.v x ∈ Ioc (response o a x) V := by
    refine ⟨hi.symm.trans_lt (smaller R hx hρ hs hu.2),?_⟩
    rcases hu.1.eq_or_lt with e|e
    · exact (show (receiver R ρ hρ).load.v x = V from (loading R hx (hv.trans hV) hρ).mpr e.symm).le
    exact (smaller R hx hr hρ e).le.trans_eq lo
  exact pair_at _ hx hd (hp _ k) rfl

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.spectrum
#print axioms Kasumi.Impact.Echo.pair_at
#print axioms Kasumi.Impact.Echo.select_pair
#print axioms Kasumi.Impact.Echo.fixed_receiver_eos
#print axioms Kasumi.Impact.Echo.smaller
#print axioms Kasumi.Impact.Echo.split_density
