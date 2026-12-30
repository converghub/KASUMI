import ImpactEnvelopeSix

/-! Relaxed pressure and temperature exist even at excluded endpoints. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {t u P T : ℝ}


def Relaxed (t : ℝ) (p : Plane) (f : Plane → ℝ) (S : Set Plane) (u : ℝ) (r : Quote) :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∀ x ∈ S, 0 ≤ slack t p u f x r

theorem relax_member (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f)
    (hn : p ∉ S) (hu : u ∈ Window t p f S) :
    ∃ r, Relaxed t p f S u r := by
  obtain ⟨r,hr,hh,h⟩ := (window_ack ht hs hf hn).mp hu
  exact ⟨r,hr.le,hh.le,fun x hx => (h x hx).le⟩

theorem quote_lipschitz {x : Plane} {r : Quote} (ht : 0 < t)
    (h : 0 ≤ slack t p u f x r) :
    (t*(r.1-pval f x))^2+(t*(r.2-tval f x))^2 ≤ (x 0-p 0)^2+(p 1-x 1)^2 := by
  rw [slack,le_min_iff] at h
  unfold penalty at h
  linear_combination 2*t*h.1 + 2*t*h.2 +
    sq_nonneg (t*(r.1-pval f x) - (x 0-p 0)) +
    sq_nonneg (t*(r.2-tval f x) - (p 1-x 1))

theorem bounded_quotes (ht : 0 < t) (he : S.Nonempty) :
    ∃ K : Set Quote, IsCompact K ∧ ∀ u r, Relaxed t p f S u r → r ∈ K := by
  obtain ⟨x,hx⟩ := he
  let d := (x 0-p 0)^2+(p 1-x 1)^2
  refine ⟨Icc 0 (pval f x + (d+1)/t) ×ˢ Icc 0 (tval f x + (d+1)/t),
    isCompact_Icc.prod isCompact_Icc,fun u r h => ?_⟩
  have hb := quote_lipschitz ht (h.2.2 x hx)
  change _ ≤ d at hb
  refine ⟨⟨h.1,?_⟩,h.2.1,?_⟩
  · rw [← sub_le_iff_le_add',le_div_iff₀ ht]
    nlinarith [sq_nonneg (t*(r.1-pval f x) - 1),sq_nonneg (t*(r.2-tval f x))]
  · rw [← sub_le_iff_le_add',le_div_iff₀ ht]
    nlinarith [sq_nonneg (t*(r.2-tval f x) - 1),sq_nonneg (t*(r.1-pval f x))]

theorem slack_joint (x : Plane) :
    Continuous (fun z : ℝ × Quote => slack t p z.1 f x z.2) := by
  unfold slack penalty
  fun_prop

theorem relax_limit (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f)
    (hn : p ∉ S) (he : S.Nonempty) (hu : u ∈ closure (Window t p f S)) :
    ∃ r, Relaxed t p f S u r := by
  obtain ⟨K,hK,hb⟩ := bounded_quotes (p := p) (f := f) ht he
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp hu
  choose r hr using fun n => relax_member ht hs hf hn (hv n)
  obtain ⟨s,_,φ,hφ,hq⟩ := hK.tendsto_subseq (fun n => hb _ _ (hr n))
  have h1 : Tendsto (fun n : ℕ => (r (φ n)).1) atTop (𝓝 s.1) := continuous_fst.continuousAt.tendsto.comp hq
  have h2 : Tendsto (fun n : ℕ => (r (φ n)).2) atTop (𝓝 s.2) := continuous_snd.continuousAt.tendsto.comp hq
  refine ⟨s,ge_of_tendsto' h1 (fun n => (hr (φ n)).1),
    ge_of_tendsto' h2 (fun n => (hr (φ n)).2.1),?_⟩
  intro x hx
  have hm := (slack_joint (t := t) (p := p) (f := f) x).continuousAt.tendsto.comp
    ((hl.comp hφ.tendsto_atTop).prodMk_nhds hq)
  exact ge_of_tendsto' hm (fun n => (hr (φ n)).2.2 x hx)

theorem approach {r : Quote} (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f)
    (hn : p ∉ S) (hr : Relaxed t p f S u r) :
    u ∈ closure (Window t p f S) := by
  obtain ⟨s,h₁,h₂,h⟩ := (window_ack ht hs hf hn).mp (window_member hf)
  have hcont : Continuous (fun b : ℝ => (1-b)*u+b*f p) := by fun_prop
  have hlim : Tendsto (fun b : ℝ => (1-b)*u+b*f p) (𝓝[>] 0) (𝓝 u) := by
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply isClosed_closure.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos))] with b hb hlt
  have h0 : 0 < b := hb
  have ha : 0 ≤ 1-b := sub_nonneg.mpr (le_of_lt hlt)
  refine subset_closure ((window_ack ht hs hf hn).mpr
    ⟨(1-b) • r+b • s,add_pos_of_nonneg_of_pos (mul_nonneg ha hr.1) (mul_pos h0 h₁),
    add_pos_of_nonneg_of_pos (mul_nonneg ha hr.2.1) (mul_pos h0 h₂),?_⟩)
  intro x hx
  exact lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (mul_nonneg ha (hr.2.2 x hx)) (mul_pos h0 (h x hx)))
    (slack_mix ht.le ha h0.le (by ring) x r s (f p))

theorem window_closed (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f)
    (hn : p ∉ S) (he : S.Nonempty) :
    (∃ r, Relaxed t p f S u r) ↔
      u ∈ Icc (sInf (Window t p f S)) (sSup (Window t p f S)) := by
  have heq := window_span ht hs hf hn he
  have hp := heq.subset (window_member hf)
  have hcl : closure (Window t p f S) =
      Icc (sInf (Window t p f S)) (sSup (Window t p f S)) :=
    (congrArg closure heq).trans (closure_Ioo (hp.1.trans hp.2).ne)
  rw [← hcl]
  exact ⟨fun ⟨_,hr⟩ => approach ht hs hf hn hr,relax_limit ht hs hf hn he⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.relax_member
#print axioms Kasumi.Impact.Envelope.quote_lipschitz
#print axioms Kasumi.Impact.Envelope.bounded_quotes
#print axioms Kasumi.Impact.Envelope.slack_joint
#print axioms Kasumi.Impact.Envelope.relax_limit
#print axioms Kasumi.Impact.Envelope.approach
#print axioms Kasumi.Impact.Envelope.window_closed
