import ImpactEnvelopeTicket

/-! A checked interval is exact even when all calibrated constitutive germs are retained. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {A : ι → Reading} {F : Plane → ℝ} {τ s u L H : ℝ}


variable {t : Ticket ι}

theorem reads_fits {G : Plane → ℝ} (hr : Reads A F) (he : Fits F G (range (site ∘ A))) :
    Reads A G := by
  intro i
  have h : G =ᶠ[𝓝 (site (A i))] F := he _ (mem_range_self i)
  exact ⟨h.eq_of_nhds.trans (hr i).1,h.fderiv_eq.trans (hr i).2⟩

theorem ticket_reach [Finite ι] (ha : Audited A τ s L H t) (hf : Stable F)
    (hr : Reads A F) (hu : u ∈ Ioo L H) :
    ∃ G, Good cone G ∧ Fits F G (range (site ∘ A)) ∧ G (pair τ s) = u := by
  have hc := (finite_range (site ∘ A)).isCompact
  have hk := known_stable hf (table_positive ha.1)
  apply stable_both hc hk (site_away ha)
  obtain ⟨_,_,_,_,hb,_,hP,hT,hg,_⟩ := ha
  · rintro _ ⟨i,rfl⟩
    rw [Function.comp_apply,tangent_reading hr,fst,snd]
    exact (hb i).trans_lt hu.1
  · apply (direct_iff hc (compatible_cont hk)).mpr
    obtain ⟨_,_,_,_,_,_,hP,hT,hg,_⟩ := ha
    apply weighted_ceiling (F := F) hP hT _ hu.2
    rintro _ ⟨i,rfl⟩
    rw [Function.comp_apply,(hr i).1,site,fst,fst,snd,snd]
    exact hg i

theorem ticket_spectrum [Finite ι] (ha : Audited A τ s L H t)
    (hf : Stable F) (hr : Reads A F) :
    Spectrum (pair τ s) F (range (site ∘ A)) = Ioo L H := by
  ext v
  constructor
  · rintro ⟨G,hG,he,rfl⟩
    exact ticket_bound ha hG (reads_fits hr he)
  · intro h
    obtain ⟨G,hG,he,hu⟩ := ticket_reach ha hf hr h
    exact ⟨G,fun y _ => hG y,he,hu⟩

def Answer (A : ι → Reading) (τ s L H : ℝ) :=
  L < H ∧ (∃ F, Good cone F ∧ Reads A F) ∧
  {u | ∃ F, Stable F ∧ Reads A F ∧ F (pair τ s) = u} = Ioo L H ∧
  ∀ F, Stable F → Reads A F → Spectrum (pair τ s) F (range (site ∘ A)) = Ioo L H

theorem certificate [Finite ι] (ha : Audited A τ s L H t) : Answer A τ s L H := by
  letI : Nonempty ι := ⟨t.base⟩
  have e := fill_table ha.1
  refine ⟨ha.2.2.2.1,e,?_,fun _ => ticket_spectrum ha⟩
  obtain ⟨F,hF,hr⟩ := e
  ext v
  constructor
  · rintro ⟨G,hg,h,rfl⟩
    exact ticket_bound ha hg h
  · intro h
    obtain ⟨G,hG,he,hv⟩ := ticket_reach ha (fun y _ => hF y) hr h
    exact ⟨G,fun y _ => hG y,reads_fits hr he,hv⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.reads_fits
#print axioms Kasumi.Impact.Envelope.ticket_reach
#print axioms Kasumi.Impact.Envelope.ticket_spectrum
#print axioms Kasumi.Impact.Envelope.certificate
