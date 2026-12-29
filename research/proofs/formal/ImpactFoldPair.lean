import ImpactFoldNoise

/-! The pressure is held fixed while the receiver is changed.
Every ambiguous pair straddles exactly one stationary gas law. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b c : Fluid} {x v : ℝ}

theorem trace_continuous (hx : 0 ≤ x) (hd : x ≤ o.d) :
    ContinuousOn (traceAt o x) o.allowed :=
  fun _ h => (trace_deriv h hx hd).continuousAt.continuousWithinAt

theorem fold_between (ha : Fits o a) (hc : Fits o c) (hg : a.g.γ < c.g.γ)
    (hx : 0 ≤ x) (hd : x < o.d) (h : response o a x = response o c x) :
    ∃! b : Fluid, ∃ hb : Fits o b, b.g.γ ∈ Ioo a.g.γ c.g.γ ∧ critical hb = x := by
  have hi : Icc a.g.γ c.g.γ ⊆ o.allowed := by
    intro t ht
    exact filled ha hc (by rwa [uIcc_of_le hg.le])
  rw [←trace_eq ha hx hd.le,←trace_eq hc hx hd.le] at h
  obtain ⟨g,hg',he⟩ := exists_hasDerivAt_eq_zero hg
    ((trace_continuous hx hd.le).mono hi) h
    (fun _ ht => trace_deriv (hi (Ioo_subset_Icc_self ht)) hx hd.le)
  have hb := Shot.fits (fills ha hc hg')
  have hy := (trace_sign hb hx hd).2.1.mp he
  refine ⟨_,⟨hb,hg',hy⟩,?_⟩
  rintro b ⟨hb',_,he'⟩
  apply hb'.unique hb
  rcases lt_trichotomy b.g.γ g with hv|hv|hv
  · exact ((critical_order hb' hb hv).ne (he'.trans hy.symm)).elim
  · exact hv
  exact ((critical_order hb hb' hv).ne (hy.trans he'.symm)).elim

theorem critical_min (ha : Fits o a) (hb : Fits o b) (hx : critical ha = x) :
    softFactor o * (o.d-x) * (b.g.γ-a.g.γ)^2 ≤ response o b x - response o a x := by
  have hp := critical_location ha
  rw [hx] at hp
  have hd : x < o.d := hp.2.trans (by linarith [o.rise])
  have k := tangent_support ha hb hp.1.le hd.le
  rw [(trace_sign ha hp.1.le hd).2.1.mpr hx,zero_mul,zero_add] at k
  exact k

theorem critical_strict (ha : Fits o a) (hb : Fits o b) (hx : critical ha = x)
    (hn : b ≠ a) : response o a x < response o b x := by
  have hd : x < o.d := hx.symm.trans_lt
    ((critical_location ha).2.trans (by linarith [o.rise]))
  have k : b.g.γ ≠ a.g.γ := fun e => hn (hb.unique ha e)
  exact sub_pos.mp ((mul_pos (mul_pos (factor_positive o) (sub_pos.mpr hd))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr k))).trans_le (critical_min ha hb hx))

theorem intermediate_trace (ha : Fits o a) (hc : Fits o c) (hg : a.g.γ < c.g.γ)
    (hx : 0 ≤ x) (hd : x ≤ o.d) (h : v ∈ uIcc (response o a x) (response o c x)) :
    ∃ b : Fluid, Fits o b ∧ b.g.γ ∈ Icc a.g.γ c.g.γ ∧ response o b x = v := by
  have hi : Icc a.g.γ c.g.γ ⊆ o.allowed := by
    intro t ht
    exact filled ha hc (by rwa [uIcc_of_le hg.le])
  rw [←trace_eq ha hx hd,←trace_eq hc hx hd] at h
  have h₁ := (trace_continuous hx hd).mono hi
  have h₂ : ContinuousOn (traceAt o x) (uIcc a.g.γ c.g.γ) := by rwa [uIcc_of_le hg.le]
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc h₂ h
  rw [uIcc_of_le hg.le] at ht
  have hb := Shot.fits (hi ht)
  exact ⟨_,hb,ht,(trace_eq hb hx hd).symm.trans he⟩

def TwoLaws (o : Shot) (x v : ℝ) :=
  ∃ a c : Fluid, Fits o a ∧ Fits o c ∧ a.g.γ < c.g.γ ∧ response o a x = v ∧
    response o c x = v

theorem split_fold (hb : Fits o b) (hg : b.g.γ < o.G) (hx : critical hb = x) :
    ∃ V > response o b x, ∀ v ∈ Ioc (response o b x) V, TwoLaws o x v := by
  obtain ⟨l,hl,lb⟩ := exists_between b.g.exponent
  obtain ⟨r,br,hr⟩ := exists_between hg
  let a := o.material l (o.open_allowed ⟨hl,lb.trans hg⟩)
  let c := o.material r (o.open_allowed ⟨b.g.exponent.trans br,hr⟩)
  have ha : Fits o a := Shot.fits _
  have hc : Fits o c := Shot.fits _
  have ql := critical_strict hb ha hx (fun e => lb.ne
    (congrArg (fun u : Fluid => u.g.γ) e))
  have qr := critical_strict hb hc hx (fun e => br.ne'
    (congrArg (fun u : Fluid => u.g.γ) e))
  have hp := critical_location hb
  rw [hx] at hp
  have hd : x ≤ o.d := hp.2.le.trans (by linarith [o.rise])
  refine ⟨_,lt_min ql qr,fun v hv => ?_⟩
  obtain ⟨a',ha',ha₀,ha₁⟩ := intermediate_trace ha hb lb hp.1.le hd
    (v := v) (by rw [uIcc_of_ge ql.le]; exact ⟨hv.1.le,hv.2.trans (min_le_left _ _)⟩)
  obtain ⟨c',hc',hc₀,hc₁⟩ := intermediate_trace hb hc br hp.1.le hd
    (v := v) (by rw [uIcc_of_le qr.le]; exact ⟨hv.1.le,hv.2.trans (min_le_right _ _)⟩)
  have he : a'.g.γ ≠ b.g.γ := by
    intro eqn
    rw [ha'.unique hb eqn] at ha₁
    exact hv.1.ne ha₁
  exact ⟨a',c',ha',hc',(ha₀.2.lt_of_ne he).trans_le hc₀.1,ha₁,hc₁⟩

theorem fold_iff (hx : 0 ≤ x) (hd : x < o.d) :
    (∃ v, TwoLaws o x v) ↔ ∃ b : Fluid, ∃ hb : Fits o b, b.g.γ < o.G ∧ critical hb = x := by
  constructor
  · rintro ⟨_,a,c,ha,hc,hg,h₁,h₂⟩
    obtain ⟨b,⟨hb,ht,hk⟩,_⟩ := fold_between ha hc hg hx hd (h₁.trans h₂.symm)
    exact ⟨b,hb,ht.2.trans_le hc.allowed.2.1,hk⟩
  rintro ⟨b,hb,hg,e⟩
  obtain ⟨V,hV,k⟩ := split_fold hb hg e
  exact ⟨V,k V ⟨hV,le_rfl⟩⟩

theorem no_third_law (hx : 0 ≤ x) (hd : x < o.d) (ha : Fits o a) (hb : Fits o b)
    (hc : Fits o c) (hl : a.g.γ < b.g.γ) (hr : b.g.γ < c.g.γ)
    (h : response o a x = response o b x) : response o b x ≠ response o c x := by
  intro e
  exact (straddling_folds ha hb hl hx hd h).2.asymm (straddling_folds hb hc hr hx hd e).1

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.trace_continuous
#print axioms Kasumi.Impact.Echo.fold_between
#print axioms Kasumi.Impact.Echo.critical_min
#print axioms Kasumi.Impact.Echo.critical_strict
#print axioms Kasumi.Impact.Echo.intermediate_trace
#print axioms Kasumi.Impact.Echo.split_fold
#print axioms Kasumi.Impact.Echo.fold_iff
#print axioms Kasumi.Impact.Echo.no_third_law
