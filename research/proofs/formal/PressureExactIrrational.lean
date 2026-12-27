import PressureExactCertificate

/-! For every nonconstant rational data instance, any maximizing location is irrational exactly when the associated value is irrational. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (a : Data V E)

theorem rational_sample {x : ℝ} (hx : x ∈ Domain)
    (hr : ∃ t : ℚ, x=t) : ∃ q : ℚ, objective a x=q := by
  obtain ⟨t,rfl⟩ := hr
  exact ⟨(observe (dense a) t).value,(value_observed (dense a) t hx).symm⟩

theorem rational_max_iff {x : ℝ} (hx : x ∈ Domain) (hp : PeakAt (objective a) x) :
    (∃ q : ℚ, objective a x=q) ↔ ∃ t : ℚ, (t:ℝ) ∈ Domain ∧ PeakAt (objective a) t := by
  constructor
  · rintro ⟨q,he⟩
    exact has_rational_peak a hx hp he
  rintro ⟨t,ht,hm⟩
  rw [le_antisymm (hm _ hx) (hp _ ht)]
  exact rational_sample a ht ⟨t,rfl⟩

theorem irrational_iff {x : ℝ} (hx : x ∈ Domain) (hp : PeakAt (objective a) x)
    (hn : ∃ t ∈ Domain, objective a t < objective a x) :
    Irrational (objective a x) ↔ Irrational x := by
  constructor
  · intro hi
    rintro ⟨t,ht⟩
    obtain ⟨q,hq⟩ := rational_sample a hx ⟨t,ht.symm⟩
    exact hi.ne_rat q hq
  intro hi
  rintro ⟨q,hq⟩
  have hh := irrational_flat _ _ (layouts a) (weights a) (rational_data a) hx hi hp hq.symm
  obtain ⟨t,ht,hl⟩ := hn
  exact hl.ne ((hh t ht).trans hq)

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.rational_sample
#print axioms Kasumi.PressureExact.rational_max_iff
#print axioms Kasumi.PressureExact.irrational_iff
