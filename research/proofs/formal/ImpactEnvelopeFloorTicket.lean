import ImpactEnvelopeScreen

/-! A certificate for the exact feasible set. It also works when the two reported bounds cross or just touch. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {A : ι → Reading} {F : Plane → ℝ} {τ s p q u L H : ℝ}
  {t : Ticket ι}

def adjusted (a : Reading) (τ s p q : ℝ) :=
  a.U + p*(a.τ-τ) + q*(s-a.s)

structure FloorTicket (A : ι → Reading) (τ s p q L H : ℝ) (t : Ticket ι) : Prop where
  valid : Valid A
  positiveVolume : 0 < τ
  hidden : pair τ s ∉ range (site ∘ A)
  bottom : ∀ i, supportPlane (A i) τ s ≤ L
  witness : supportPlane (A t.base) τ s = L
  price : 0 ≤ p ∧ p ≤ t.P
  temperature : 0 ≤ q ∧ q ≤ t.T
  top : ∀ i, H ≤ adjusted (A i) τ s t.P t.T
  coverage : Covers (pair τ s) ((site ∘ A) ∘ t.index) t.w
  cost : (∑ i, t.w i * adjusted (A (t.index i)) τ s p q) = H

theorem tilt_reading (hr : Reads A F) (i : ι) :
    tilt (pair τ s) p q F (site (A i)) = adjusted (A i) τ s p q := by
  rw [tilt,(hr i).1]
  rfl

theorem floor_bounds (ha : FloorTicket A τ s p q L H t)
    (hf : AboveFloor (pair τ s) p q F) (hr : Reads A F) :
    F (pair τ s) ∈ Ioo L H := by
  obtain ⟨hl,hu⟩ := floor_direct (table_positive ha.valid) ha.positiveVolume ha.hidden hf
    (F := F) (fun _ _ => EventuallyEq.rfl)
  have h1 := hl _ (mem_range_self t.base)
  rw [Function.comp_apply,tangent_reading hr,fst,snd,ha.witness] at h1
  have hh := direct_bound hu _ (fun j => mem_range_self (t.index j)) t.w ha.coverage
  simp only [average,Function.comp_apply,tilt_reading hr,ha.cost] at hh
  exact ⟨h1,hh⟩

theorem floor_fill [Finite ι] (ha : FloorTicket A τ s p q L H t)
    (hf : Stable F) (hr : Reads A F) (hu : u ∈ Ioo L H) :
    ∃ G, Good cone G ∧ AboveFloor (pair τ s) p q G ∧ Fits F G (range (site ∘ A)) ∧
      G (pair τ s) = u := by
  apply floor_reach (finite_range (site ∘ A)).isCompact (known_stable hf
    (table_positive ha.valid)) ha.hidden ha.price.1 ha.temperature.1
  · rintro _ ⟨i,rfl⟩
    rw [Function.comp_apply,tangent_reading hr,fst,snd]
    exact (ha.bottom i).trans_lt hu.1
  apply weighted_ceiling (sub_nonneg.mpr ha.price.2) (sub_nonneg.mpr ha.temperature.2) _ hu.2
  rintro _ ⟨i,rfl⟩
  rw [Function.comp_apply,tilt_reading hr,site,fst,fst,snd,snd,adjusted]
  have ht := ha.top i
  unfold adjusted at ht
  linarith

theorem floor_spectrum [Finite ι] (ha : FloorTicket A τ s p q L H t) (v : ℝ) :
    (∃ F, AboveFloor (pair τ s) p q F ∧ Reads A F ∧ F (pair τ s) = v) ↔ v ∈ Ioo L H := by
  constructor
  · rintro ⟨_,hf,hr,rfl⟩
    exact floor_bounds ha hf hr
  intro hv
  letI : Nonempty ι := ⟨t.base⟩
  obtain ⟨F,hF,hr⟩ := fill_table ha.valid
  obtain ⟨G,_,hG,he,hv'⟩ := floor_fill ha (fun y _ => hF y) hr hv
  exact ⟨G,hG,reads_fits hr he,hv'⟩

variable {l r : ι}

theorem floor_range [Finite ι] (ha : FloorTicket A (A r).τ (A l).s p q L H t) (hlt : L < H) :
    Range A l r (AboveFloor (target A l r) p q) L H := by
  refine ⟨hlt.le,fun v => ?_⟩
  rw [spread,if_neg hlt.ne]
  exact floor_spectrum ha v

theorem floor_empty (ha : FloorTicket A (A r).τ (A l).s p q L H t) (hle : H ≤ L) :
    ¬ ∃ F, AboveFloor (target A l r) p q F ∧ Reads A F := by
  rintro ⟨F,hf,hr⟩
  have hu := floor_bounds ha hf hr
  exact not_lt.mpr hle (hu.1.trans hu.2)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.tilt_reading
#print axioms Kasumi.Impact.Envelope.floor_bounds
#print axioms Kasumi.Impact.Envelope.floor_fill
#print axioms Kasumi.Impact.Envelope.floor_spectrum
#print axioms Kasumi.Impact.Envelope.floor_range
#print axioms Kasumi.Impact.Envelope.floor_empty
