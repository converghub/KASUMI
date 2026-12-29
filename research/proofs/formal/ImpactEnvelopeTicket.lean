import ImpactEnvelopeReading

/-! A short arithmetic certificate, with one tangent, three weights and one feasible slope. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {A : ι → Reading} {F : Plane → ℝ} {τ s u L H : ℝ}


structure Ticket (ι : Type*) where
  base : ι
  index : Fin 3 → ι
  w : Fin 3 → ℝ
  P : ℝ
  T : ℝ

def Audited (A : ι → Reading) (τ s L H : ℝ) (t : Ticket ι) :=
  Valid A ∧ 0 < τ ∧ (∀ i, (A i).τ ≠ τ ∨ (A i).s ≠ s) ∧ L < H ∧
  (∀ i, supportPlane (A i) τ s ≤ L) ∧ supportPlane (A t.base) τ s = L ∧
  0 ≤ t.P ∧ 0 ≤ t.T ∧
  (∀ i, H ≤ (A i).U + t.P*((A i).τ-τ) + t.T*(s-(A i).s)) ∧
  (∀ i, 0 ≤ t.w i) ∧ (∑ i, t.w i) = 1 ∧
  (∑ i, t.w i * ((A (t.index i)).τ - τ)) ≤ 0 ∧
  (∑ i, t.w i * (s - (A (t.index i)).s)) ≤ 0 ∧
  (∑ i, t.w i * (A (t.index i)).U) = H

variable {t : Ticket ι}

theorem site_away (h : Audited A τ s L H t) :
    pair τ s ∉ range (site ∘ A) := by
  rintro ⟨i,he⟩
  rcases h.2.2.1 i with hn | hn
  · exact hn (congrArg (fun x : Plane => x 0) he)
  · exact hn (congrArg (fun x : Plane => x 1) he)

theorem table_positive (h : Valid A) : range (site ∘ A) ⊆ positive := by
  rintro _ ⟨i,rfl⟩
  exact (h.1 i).1

theorem ticket_bound (ha : Audited A τ s L H t) (hf : Stable F) (hr : Reads A F) :
    F (pair τ s) ∈ Ioo L H := by
  have away := site_away ha
  obtain ⟨hv,hτ,_,_,_,hb,_,_,_,hw,hm,hv',hs',he⟩ := ha
  obtain ⟨hl,hu⟩ := sampled_bounds (F := F) (f := F) positive_convex (table_positive hv)
    (show pair τ s ∈ positive from hτ) away hf (fun _ _ => EventuallyEq.rfl)
  have B := hl _ (mem_range_self t.base)
  change tangent F (site (A t.base)) _ < _ at B
  rw [tangent_reading hr, fst,snd,hb] at B
  let x := (site ∘ A) ∘ t.index
  have Q : Covers (pair τ s) x t.w := ⟨hw,hm,hv',hs'⟩
  have hh := direct_bound hu x (fun j => mem_range_self (t.index j)) t.w Q
  have eq : average F x t.w = H := by
    simpa only [average,x,Function.comp_apply,fun i => (hr i).1] using
      (show (∑ i, t.w i * (A (t.index i)).U) = H from he)
  exact ⟨B,hh.trans_eq eq⟩

theorem weighted_ceiling {p : Plane} {S : Set Plane} {P T : ℝ}
    (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hb : ∀ y ∈ S, H ≤ F y + P*(y 0-p 0) + T*(p 1-y 1)) (hu : u < H) :
    Upper p F S u := by
  rintro x hx w ⟨hw,hm,hv,hs⟩
  have h : ∑ i, w i * H ≤
      ∑ i, w i * (F (x i) + P*(x i 0-p 0) + T*(p 1-x i 1)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb _ (hx i)) (hw i)
  simp only [mul_add, mul_left_comm (w _) P, mul_left_comm (w _) T,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,hm,one_mul] at h
  unfold average
  linarith [mul_nonpos_of_nonneg_of_nonpos hP hv,mul_nonpos_of_nonneg_of_nonpos hT hs]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.site_away
#print axioms Kasumi.Impact.Envelope.table_positive
#print axioms Kasumi.Impact.Envelope.ticket_bound
#print axioms Kasumi.Impact.Envelope.weighted_ceiling
