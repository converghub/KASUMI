import medium_rv_parcels

/-! The turn time and exponent may depend on the material label. We use a
common time L by which almost every parcel has turned and at which almost
every bias is still positive. Before L the sum need not be monotone. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
open Set Filter MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s g : X → ℝ} {L T : ℝ}

theorem asynchronous_profiles (hμ : μ ≠ 0) (hL : L ∈ Ioo 0 T) (b : ℝ → X → ℝ)
    (h : ∀ᵐ x ∂μ, Profile (s x) T (fun t => b t x) ∧ s x ≤ L ∧ 0 < b L x)
    (hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (b t) μ)
    (hs : Integrable (fun x => b (s x) x) μ) (hT : Integrable (b T) μ) :
    (∃! r : ℝ, r ∈ Ioc 0 T ∧ (∫ x, b r x ∂μ) = 0) ∧
    (∃ r ∈ Ioo L T, (∫ x, b r x ∂μ) = 0 ∧
      (∀ t ∈ Ioo 0 r, 0 < ∫ x, b t x ∂μ) ∧
      (∀ t ∈ Ioc r T, (∫ x, b t x ∂μ) < 0)) := by
  let B := fun t => ∫ x, b t x ∂μ
  let M := fun x => b (s x) x - b T x
  have hM : Integrable M μ := hs.sub hT
  have hb (t) (ht : t ∈ Icc 0 T) : ∀ᵐ x ∂μ, ‖b t x‖ ≤ M x :=
    h.mono fun _ hx => profile_bound hx.1 ht
  have hi (t) (ht : t ∈ Icc 0 T) : Integrable (b t) μ :=
    hM.mono' (hm t ht) (hb t ht)
  have sub : Icc L T ⊆ Icc 0 T := Icc_subset_Icc_left hL.1.le
  have hc : ContinuousOn B (Icc L T) := by
    intro t ht
    have he : ∀ᶠ r in 𝓝[Icc L T] t, r ∈ Icc 0 T :=
      Filter.mem_of_superset self_mem_nhdsWithin sub
    exact tendsto_integral_filter_of_dominated_convergence M
      (he.mono hm) (he.mono hb) hM (h.mono fun _ hx => hx.1.cont.mono sub t ht)
  have hp (t) (ht : t ∈ Ioc 0 L) : 0 < B t := by
    have he : ∀ᵐ x ∂μ, 0 < b t x := by
      filter_upwards [h] with x hx
      obtain ⟨p,hsL,hpos⟩ := hx
      rcases le_total t (s x) with ht'|ht'
      · exact p.zero ▸ p.rise (left_mem_Icc.mpr p.start.le) ⟨ht.1.le,ht'⟩ ht.1
      · exact hpos.trans_le (p.fall.antitoneOn ⟨ht',ht.2.trans hL.2.le⟩ ⟨hsL,hL.2.le⟩ ht.2)
    simpa [B] using strict_integral hμ (integrable_zero X ℝ μ)
      (hi t ⟨ht.1.le,ht.2.trans hL.2.le⟩) he
  have hf : StrictAntiOn B (Icc L T) := by
    intro u hu t ht hut
    exact strict_integral hμ (hi _ (sub ht)) (hi _ (sub hu)) (h.mono fun _ hx =>
      hx.1.fall ⟨hx.2.1.trans hu.1,hu.2⟩ ⟨hx.2.1.trans ht.1,ht.2⟩ hut)
  have hn : B T < 0 := by
    simpa [B] using strict_integral hμ hT (integrable_zero X ℝ μ) (h.mono fun _ hx => hx.1.last)
  have hpos := hp L (right_mem_Ioc.mpr hL.1)
  obtain ⟨r,hr,hz⟩ := intermediate_value_Icc' hL.2.le hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨hn.le,hpos.le⟩)
  have hr' : r ∈ Ioo L T :=
    ⟨hr.1.lt_of_ne (by intro e; rw [← e] at hz; exact hpos.ne' hz),
     hr.2.lt_of_ne (by intro e; rw [e] at hz; exact hn.ne hz)⟩
  have ha (t) (ht : t ∈ Ioo 0 r) : 0 < B t := by
    rcases le_total t L with hl|hl
    · exact hp _ ⟨ht.1,hl⟩
    · exact hz ▸ hf ⟨hl,ht.2.le.trans hr.2⟩ hr ht.2
  have hd (t) (ht : t ∈ Ioc r T) : B t < 0 :=
    hz ▸ hf hr ⟨hr.1.trans ht.1.le,ht.2⟩ ht.1
  refine ⟨⟨r, ⟨⟨hL.1.trans hr'.1,hr.2⟩,hz⟩,?_⟩, ⟨r,hr',hz,ha,hd⟩⟩
  rintro t ⟨ht,he⟩
  rcases lt_trichotomy t r with hl|hl|hl
  · exact ((ha t ⟨ht.1,hl⟩).ne' he).elim
  · exact hl
  · exact ((hd t ⟨hl,ht.2⟩).ne he).elim

def varying_field (T : ℝ) (g : X → ℝ) (v e q : X → ℝ → ℝ) (t : ℝ) (x : X) :=
  bias T (g x) (v x) (e x) (q x) t

def varying_total (μ : Measure X) (T : ℝ) (g : X → ℝ) (v e q : X → ℝ → ℝ) (t : ℝ) :=
  ∫ x, varying_field T g v e q t x ∂μ

variable {v d e q : X → ℝ → ℝ}

theorem asynchronous_reversal (hμ : μ ≠ 0) (hL : L ∈ Ioo 0 T)
    (h : ∀ᵐ x ∂μ, Cycle (s x) T (g x) (v x) (d x) (e x) (q x) ∧
      s x ≤ L ∧ 0 < varying_field T g v e q L x)
    (hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (varying_field T g v e q t) μ)
    (hs : Integrable (fun x => varying_field T g v e q (s x) x) μ)
    (hT : Integrable (varying_field T g v e q T) μ) :
    (∃! r : ℝ, r ∈ Ioc 0 T ∧ varying_total μ T g v e q r = 0) ∧
    (∃ r ∈ Ioo L T, varying_total μ T g v e q r = 0 ∧
      (∀ t ∈ Ioo 0 r, 0 < varying_total μ T g v e q t) ∧
      (∀ t ∈ Ioc r T, varying_total μ T g v e q t < 0)) :=
  asynchronous_profiles (s := s) hμ hL (varying_field T g v e q)
    (h.mono fun _ hx => ⟨bias_profile hx.1,hx.2⟩) hm hs hT

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.asynchronous_profiles
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.asynchronous_reversal
