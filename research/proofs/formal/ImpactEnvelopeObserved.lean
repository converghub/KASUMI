import ImpactEnvelopePulse
import ImpactQuadraticEnds

/-! Exact calibration at the hidden state, and sharp caloric intervals with bounded curvature. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


variable {ι : Type*} {A : ι → Reading} {F : Plane → ℝ} {t L H : ℝ}
variable (l r : ι)

theorem measured {i : ι} (h : target A l r = site (A i)) (hr : Reads A F) :
    F (target A l r) = (A i).U ∧ dissipation A l r F = (A r).U - (A i).U ∧
    stored A l r F = (A i).U - (A l).U := by
  rw [dissipation,stored,h,(hr i).1,(hr l).1,(hr r).1]
  exact ⟨rfl,rfl,rfl⟩

theorem exact_known [Finite ι] {i : ι} (ha : Valid A) (h : target A l r = site (A i)) :
    {q | ∃ F, Stable F ∧ Reads A F ∧ dissipation A l r F = q} =
      {(A r).U - (A i).U} := by
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨G,hG,hg⟩ := fill_table ha
  ext q
  constructor
  · rintro ⟨_,_,hr,rfl⟩
    exact (measured l r h hr).2.1
  rw [mem_singleton_iff]
  rintro rfl
  exact ⟨G,fun y _ => hG y,hg,(measured l r h hg).2.1⟩

theorem bounded_known [Finite ι] {i : ι} (ht : 0 < t) (ha : FitsTable t A) (h : target A l r = site (A i)) :
    {q | ∃ F, BoundedLaw t F ∧ Reads A F ∧ dissipation A l r F = q} =
      {(A r).U - (A i).U} := by
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨G,hG,hg⟩ := tight_table ht ha
  ext q
  constructor
  · rintro ⟨_,_,hr,rfl⟩
    exact (measured l r h hr).2.1
  rw [mem_singleton_iff]
  rintro rfl
  exact ⟨G,hG,hg,(measured l r h hg).2.1⟩

theorem bounded_range (h : Quadratic.Complete A t (A r).τ (A l).s L H) (q : ℝ) :
    (∃ F, BoundedLaw t F ∧ Reads A F ∧ dissipation A l r F = q) ↔
      q ∈ Ioo ((A r).U-H) ((A r).U-L) := by
  constructor
  · rintro ⟨F,hF,he,rfl⟩
    have h' : F (target A l r) ∈ Ioo L H :=
      h.pointwise.subset ⟨F,hF,he,rfl⟩
    rw [dissipation,(he r).1]
    exact ⟨sub_lt_sub_left h'.2 _,sub_lt_sub_left h'.1 _⟩
  · intro hq
    have hv : (A r).U-q ∈ Ioo L H := ⟨by linarith [hq.2],by linarith [hq.1]⟩
    rw [←h.pointwise] at hv
    obtain ⟨F,hF,he,hq'⟩ := hv
    exact ⟨F,hF,he,by rw [dissipation,(he r).1,target,hq',sub_sub_cancel]⟩

theorem bounded_risk (h : Quadratic.Complete A t (A r).τ (A l).s L H) (y radius : ℝ) :
    (∀ F, BoundedLaw t F → Reads A F → |dissipation A l r F - y| ≤ radius) ↔
    |y-((A r).U-(L+H)/2)| + (H-L)/2 ≤ radius := by
  have ha := Interface.Germ.open_minimax (sub_lt_sub_left h.solved.lt (A r).U) y radius
  rw [show ((A r).U-H+((A r).U-L))/2 = (A r).U-(L+H)/2 by ring,
    show (A r).U-L-((A r).U-H) = H-L by ring] at ha
  rw [←ha]
  constructor
  · intro he q hq
    obtain ⟨F,hF,hr,rfl⟩ := (bounded_range l r h q).mpr hq
    exact he F hF hr
  exact fun hh F hF hr => hh _ ((bounded_range l r h _).mp ⟨F,hF,hr,rfl⟩)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.measured
#print axioms Kasumi.Impact.Envelope.exact_known
#print axioms Kasumi.Impact.Envelope.bounded_known
#print axioms Kasumi.Impact.Envelope.bounded_range
#print axioms Kasumi.Impact.Envelope.bounded_risk
