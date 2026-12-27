import PressureWorkBoundary

/-! A candidate parameter and one pressure vector prove maximality by a linear solve and two scalar signs. Every real maximum admits such a pair. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {z : Vec V}

def SupportAt (u : Vec E) (p : Vec V) {b : ℝ} (hb : b ∈ Domain) (z : Vec V) :=
  Solves (interpolate g k hb) u z ∧ -b*rate g k p z ≤ 0 ∧ (1-b)*rate g k p z ≤ 0

theorem support_rate {b : ℝ} {hb : b ∈ Domain}
    (hz : SupportAt g k u p hb z) {t : ℝ} (ht : t ∈ Domain) :
    (t-b)*rate g k p z ≤ 0 := by
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hz.2.1,
    mul_nonpos_of_nonneg_of_nonpos ht.1 hz.2.2]

include hs hw

theorem support_iff_peak {b : ℝ} (hb : b ∈ Domain) :
    PeakAt (workAt g k u p f) b ↔ ∃ z, SupportAt g k u p hb z := by
  constructor
  · intro hp
    rcases hb.1.eq_or_lt with h|h
    · subst b
      obtain ⟨x,hx⟩ := adapt g k hs u
      have hm := (left_maximum g k hs hw p f hx).mp hp
      refine ⟨x,?_,by simp,by simpa using hm⟩
      rw [first_graph]
      exact hx.1
    rcases hb.2.eq_or_lt with h'|h'
    · subst b
      obtain ⟨x,hx⟩ := adapt k g ⟨hs.1.symm,hs.2.symm⟩ u
      have hm := (right_maximum g k hs hw p f hx).mp hp
      refine ⟨x,?_,by simpa using hm,by simp⟩
      rw [last_graph g k hs]
      exact hx.1
    have hq := solved (interpolate g k hb) u 0
    have hm := (peak_interior g k hs hw p f hb hq h h').mp hp
    exact ⟨_,hq,by simp [rate,hm],by simp [rate,hm]⟩
  rintro ⟨x,hx⟩ t ht
  exact (rate_upper g k hs hw p f hb hx.1 t ht).trans
    (add_le_of_nonpos_right (support_rate g k p hx ht))

theorem saddle (u : Vec E) : ∃ b, ∃ hb : b ∈ Domain, ∃ z,
    PeakAt (workAt g k u p f) b ∧ SupportAt g k u p hb z := by
  obtain ⟨b,hb,hm⟩ := peak_exists (exact_cuts g k hs hw u p f) (fun _ _ => zero_div _)
  obtain ⟨x,hx⟩ := (support_iff_peak g k hs hw p f hb).mp hm
  exact ⟨b,hb,x,hm,hx⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.support_rate
#print axioms Kasumi.PressureWork.support_iff_peak
#print axioms Kasumi.PressureWork.saddle
