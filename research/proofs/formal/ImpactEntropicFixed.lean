import ImpactEntropicDecoder

/-! Compare two auxiliary instruments on the same primary data.
For a fixed shock shot, liquid and downstream controls, an arbitrarily
small positive error before discrimination can destroy exact uniform
recovery. Bounded errors after branch discrimination have a sharp
positive threshold. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Film Echo Set

def fixed (o : Shot) (R : Fluid) (C : Controls) :=
  {m : Trial | m.o = o ∧ m.d = C.d ∧ m.S.liquid = R ∧ onControls C m.S m.u}

variable {o : Shot} {R : Fluid} {C : Controls} {ε : ℝ} {X : Trial → ℝ}

theorem injective_on_fixed (h : R.Z o.d ≠ o.Z ∨ identifies o) (C : Controls) :
    InjOn observed (fixed o R C) := by
  intro m hm n _ he
  by_contra hn
  obtain ⟨hz,_,hs⟩ := observed_collision he hn
  rcases h with h|h
  · rw [hm.2.2.1,Fluid.load_Z,hm.1] at hz
    exact h hz
  rw [←hm.1] at h
  exact hn (same_trial he (h _ _ m.fit (align_data he).second hs))

theorem continuous_obstruction (hr : R.p = o.p) (hz : R.Z o.d = o.Z)
    (C : Controls) (h : ¬ identifies o) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ContinuousAt f (vertex o))
    (hx : ∀ m ∈ fixed o R C, X m = f (coordinateOf m.o m.a)) :
    ∃ m n, meets (fixed o R C) X ε m n ∧ m ≠ n ∧ m.a.g.γ < n.a.g.γ ∧
      (Solution.ledger m.d m.u).front < (Solution.ledger n.d n.u).front := by
  obtain ⟨a,b,ha,hb,hg,he,hs⟩ := close_readings h hε hf
  obtain ⟨S,T,u,v,q,k,hR,_,h₁,h₂,hh⟩ := matched_run ha hb hg he hr hz C
  let m : Trial := ⟨o,C.d,a,S,u,ha,q.gas,q.oriented,q.thermal⟩
  let n : Trial := ⟨o,C.d,b,T,v,hb,q.other,q.stable,q.thermal.trans_eq q.shared.start⟩
  have hm : m ∈ fixed o R C := ⟨rfl,rfl,hR,h₁⟩
  have hn : n ∈ fixed o R C := ⟨rfl,rfl,q.liquid.symm.trans hR,h₂⟩
  refine ⟨m,n,⟨hm,hn,data_equal q k hh,?_⟩,?_,hg,k.gap⟩
  · rw [hx m hm,hx n hn]
    exact hs.le
  intro e
  exact hg.ne (congrArg (fun t : Trial => t.a.g.γ) e)

theorem continuous_criterion (hr : R.p = o.p) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ContinuousAt f (vertex o))
    (hx : ∀ m ∈ fixed o R C, X m = f (coordinateOf m.o m.a)) :
    (∃ Q, decodes (fixed o R C) X ε Q) ↔ R.Z o.d ≠ o.Z ∨ identifies o := by
  rw [decode_iff,five_exact]
  refine ⟨fun h => ?_,fun h _ _ h₁ => injective_on_fixed h C h₁.1 h₁.2.1 h₁.2.2.1⟩
  by_contra! he
  obtain ⟨m,n,h₁,h₂,_⟩ := continuous_obstruction hr he.1 C he.2 hε hf hx
  exact h₂ (h m n h₁)

theorem fixed_injective_iff (hr : R.p = o.p) (C : Controls) :
    InjOn observed (fixed o R C) ↔ R.Z o.d ≠ o.Z ∨ identifies o := by
  refine ⟨fun h => ?_,fun h => injective_on_fixed h C⟩
  apply (continuous_criterion (C := C) (X := fun _ => 0) hr zero_lt_one
    (f := fun _ => 0) continuousAt_const (fun _ _ => rfl)).mp
  rw [decode_iff,five_exact]
  exact fun _ _ h₁ => h h₁.1 h₁.2.1 h₁.2.2.1

theorem fixed_thermometer (hr : R.p = o.p) (C : Controls) (hε : 0 ≤ ε) :
    (∃ Q, decodes (fixed o R C) logTemperature ε Q) ↔
      ε = 0 ∨ R.Z o.d ≠ o.Z ∨ identifies o := by
  rcases hε.eq_or_lt with h|h
  · subst ε
    exact iff_of_true (decode_iff.mpr (thermometer_exact _)) (.inl rfl)
  rw [or_iff_right h.ne']
  refine continuous_criterion hr h (thermal_continuous o) (fun m hm => ?_)
  rw [logTemperature,thermal_formula m.fit,hm.1]

theorem fixed_bit (hr : R.p = o.p) (C : Controls) (ε : ℝ) :
    (∃ Q, decodes (fixed o R C) branchBit ε Q) ↔
      ε < 1 ∨ R.Z o.d ≠ o.Z ∨ identifies o := by
  rw [bit_threshold,fixed_injective_iff hr C]

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.injective_on_fixed
#print axioms Kasumi.Impact.Entropic.continuous_obstruction
#print axioms Kasumi.Impact.Entropic.continuous_criterion
#print axioms Kasumi.Impact.Entropic.fixed_injective_iff
#print axioms Kasumi.Impact.Entropic.fixed_thermometer
#print axioms Kasumi.Impact.Entropic.fixed_bit
