import PressureExactPacket

/-! Soundness holds for any supplied packet, regardless of how the two pressure vectors were generated. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork

theorem bound_implies_order {F : ℝ → ℝ} {q L U : ℚ} {s : Ordering} {x : ℝ}
    (hx : x ∈ Domain) (hp : PeakAt F x)
    (hl : (L:ℝ) ≤ F x) (hu : F x ≤ U) (h : proves s q L U=true) :
    ExactOrder F q s := by
  have h₀ : (∀ t ∈ Domain, F t<q) ↔ F x<q :=
    ⟨fun hh => hh x hx,fun hh t ht => (hp t ht).trans_lt hh⟩
  have h₁ : ((∃ t ∈ Domain, F t=q) ∧ (∀ t ∈ Domain, F t≤q)) ↔ F x=q := by
    constructor
    · rintro ⟨⟨t,ht,ht'⟩,hh⟩
      exact le_antisymm (hh x hx) (ht'.ge.trans (hp t ht))
    exact fun he => ⟨⟨x,hx,he⟩,fun t ht => (hp t ht).trans he.le⟩
  have h₂ : (∃ t ∈ Domain, (q:ℝ)<F t) ↔ (q:ℝ)<F x := by
    constructor
    · rintro ⟨t,ht,ht'⟩
      exact ht'.trans_le (hp t ht)
    exact fun hh => ⟨x,hx,hh⟩
  rw [ExactOrder,h₀,h₁,h₂]
  cases s with
  | lt =>
    have he : U<q := of_decide_eq_true h
    have ht : F x<q := hu.trans_lt (by exact_mod_cast he)
    simp [ht,ht.ne,not_lt.mpr ht.le]
  | gt =>
    have he : q<L := of_decide_eq_true h
    have ht : (q:ℝ)<F x := lt_of_lt_of_le (by exact_mod_cast he) hl
    simp [ht,ht.ne',not_lt.mpr ht.le]
  | eq =>
    have he : L=q ∧ U≤q := of_decide_eq_true h
    rw [he.1] at hl
    have hz := le_antisymm (hu.trans (by exact_mod_cast he.2)) hl
    simp [hz]

theorem check_sound {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {a : Data V E} (c : Engine a) (q : ℚ) (s : Ordering) (m : Packet V)
    (h : check c q s m=true) : ExactOrder (objective a) q s := by
  rw [check,Bool.and_eq_true,decide_eq_true_iff] at h
  obtain ⟨⟨hl,hu,hs⟩,hp⟩ := h
  have ht : (m.atParam:ℝ) ∈ Domain :=
    ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  have hz := (primal_iff c m ht).mp hs
  obtain ⟨x,hx,hm⟩ := has_peak a
  exact bound_implies_order hx hm ((primal_value c ht hz).trans_le (hm _ ht))
    (packet_upper c _ hx) hp

theorem tighter_certificate {F : ℝ → ℝ} {q L U : ℚ} {r : Report}
    (h : Certificate F q r) (hl : L=lower r) (hu : U≤upper r) :
    proves (sign q r) q L U=true := by
  subst L
  unfold sign
  split
  · rename_i he
    exact decide_eq_true he
  rename_i hn
  split
  · rename_i he
    exact decide_eq_true (hu.trans_lt he)
  rename_i hn'
  have hz := (((finished q r).mp h.closed).resolve_left hn).resolve_left hn'
  have hh : upper r=q := le_antisymm (hz.trans_le (le_of_not_gt hn)) (le_of_not_gt hn')
  exact decide_eq_true (show lower r=q ∧ U≤q from ⟨hz.symm.trans hh,hu.trans hh.le⟩)

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.bound_implies_order
#print axioms Kasumi.PressureExact.check_sound
#print axioms Kasumi.PressureExact.tighter_certificate
