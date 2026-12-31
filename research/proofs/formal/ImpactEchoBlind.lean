import ImpactEchoResponse
import ImpactQuarter
import ImpactPackage

/-! A second, unavoidable blind pressure for a given pair of gas laws.
It lies strictly below one quarter of the original pressure rise. The contact
observation here keeps pressure and normal speed but no gas fan edges. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b : Fluid} (ha : Fits o a) (hb : Fits o b)

include ha hb in
theorem blind_ordered (hg : a.g.γ < b.g.γ) :
    ∃ t ∈ Ioo 0 (o.d/4), ∀ x, 0 ≤ x →
      (response o a x = response o b x ↔ x = o.d ∨ x = t) := by
  obtain ⟨z,hz,he,hL,hR⟩ := crossing (shapes hb hg)
  refine ⟨pressure o z,⟨?_,?_⟩,fun x hx => ?_⟩
  · exact ((limits o).2.2.symm.trans_lt (order o hz.2))
  · have hc := quarter_cut (shapes hb hg)
      ⟨(neg_lt_zero.mpr (positive o)).trans hz.1,hz.2⟩ he
    have hs : pressure o (halfWidth o/2) = o.d/4 := by
      rw [pressure,←mul_div_assoc,width_eq]
      ring
    exact (order o hc).trans_eq hs
  rcases lt_or_ge o.d x with h|h
  · have hl := ((order o hz.1).trans_eq (limits o).2.1).trans (half_lt_self o.rise)
    exact iff_of_false (compression_strict ha hb hg h).ne
      (fun v => v.elim h.ne' (hl.trans h).ne')
  rw [rarefaction ha hx h,rarefaction hb hx h,add_right_inj,
    mul_right_inj' (scale_pos o).ne']
  have hu := in_domain o hx h
  have hs : coord o x = -halfWidth o ↔ x = o.d := by
    rw [←(order o).injective.eq_iff,coordinate,(limits o).1]
  rw [←hs,←show coord o x = z ↔ x = pressure o z by
    rw [←(order o).injective.eq_iff,coordinate]]
  constructor
  · intro hh
    rcases hu.1.eq_or_lt with hf|hf
    · exact .inl hf.symm
    right
    exact le_antisymm (le_of_not_gt (fun hq => (hR _ ⟨hq,hu.2⟩).ne hh))
      (le_of_not_gt (fun hq => (hL _ ⟨hf,hq⟩).ne' hh))
  rintro (hq|hq)
  · rw [hq,origin a.g.exponent (positive o),origin b.g.exponent (positive o)]
  exact hq.symm ▸ he

include ha hb in
theorem blind (ne : a ≠ b) :
    ∃ t ∈ Ioo 0 (o.d/4), ∀ x, 0 ≤ x →
      (response o a x = response o b x ↔ x = o.d ∨ x = t) := by
  rcases lt_or_gt_of_ne (show a.g.γ ≠ b.g.γ from fun h => ne (ha.unique hb h)) with h|h
  · exact blind_ordered ha hb h
  obtain ⟨t,ht,he⟩ := blind_ordered hb ha h
  exact ⟨t,ht,fun x hx => eq_comm.trans (he x hx)⟩

include ha hb in
theorem observed (ne : a ≠ b) :
    ∃ t ∈ Ioo 0 (o.d/4), ∀ L : Load,
      ((incident o a).star L = (incident o b).star L ↔
       L.Z o.d = o.Z ∨ L.v t = response o a t) := by
  obtain ⟨t,ht,he⟩ := blind ha hb ne
  refine ⟨t,ht,fun L => ?_⟩
  rw [star_equal L,he _ ((incident o a).star_pos L).le,transmitted L ht.1.le]
  exact or_congr (by simpa only [incident,Incident.Z,ha.Z] using (incident o a).matched L) Iff.rfl

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.blind_ordered
#print axioms Kasumi.Impact.Echo.blind
#print axioms Kasumi.Impact.Echo.observed
