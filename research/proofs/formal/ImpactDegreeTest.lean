import ImpactDegreeBound

/-! A complete test for attaining degree eight. When the test fails the contrast has degree at most four. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

theorem remove_coeff {K : FieldQ} (hb : b ∈ K) (hb' : b ≠ 0) (hab : a*b ∈ K) :
    a ∈ K := by
  simpa only [mul_div_cancel_right₀ _ hb'] using K.div_mem hab hb

theorem nonbase_ne (h : b ∉ base) : b ≠ 0 := fun e => h (e.symm ▸ base.zero_mem)

theorem share_root (ha : a ∈ base) (hb : b^2 ∈ base) (hc : c^2 ∈ base) (he : c*b ∈ base) :
    Binomial (a+b+c) := by
  refine ⟨a,ha,b+c,?_,by ring⟩
  have e : (b+c)^2 = b^2+c^2+2*(c*b) := by ring
  rw [e]
  exact base.add_mem (base.add_mem hb hc) (base.mul_mem (twice_mem base) he)

theorem lower_degree (ha : a ∈ base) (hb : b^2 ∈ base) (hc : c^2 ∈ base)
    (hz : z^2 ∈ base) (h : ¬(a ≠ 0 ∧ Independent b c z)) :
    AtMost 4 (z*(a+b+c)) := by
  by_cases h1 : b ∈ base
  · exact root_factor ⟨_,base.add_mem ha h1,c,hc,rfl⟩ hz
  by_cases h2 : c ∈ base
  · exact root_factor ⟨_,base.add_mem ha h2,b,hb,by ring⟩ hz
  by_cases h3 : c*b ∈ base
  · exact root_factor (share_root ha hb hc h3) hz
  obtain ⟨hn,hd⟩ := all_products hb hc h1 h2 h3
  let K := step base b hb
  have hck : c^2 ∈ K := incl hb hc
  let L := step K c hck
  letI := finite_step hb
  letI := finite_step hck
  have hL : base ≤ L := bot_le
  have hb' : b ∈ L := incl hck (self hb)
  have hc' : c ∈ L := self hck
  by_cases ht : z ∈ L
  · have hm := L.mul_mem ht (L.add_mem (L.add_mem (hL ha) hb') hc')
    exact ⟨integral hm,(degree_le hm).trans hd.le⟩
  have hh : Independent b c z := ⟨hb,hc,hz,h1,h2,fun e => ht (hL e),h3,
    fun e => ht (remove_coeff hb' (nonbase_ne h1) (hL e)),
    fun e => ht (remove_coeff hc' (nonbase_ne h2) (hL e)),
    fun e => ht (remove_coeff hc' (nonbase_ne h2) (remove_coeff hb' (nonbase_ne h1) (hL e)))⟩
  have h0 : a = 0 := by by_contra he; exact h ⟨he,hh⟩
  rw [h0,zero_add]
  exact ⟨by simpa only [zero_add] using (bound_three base.zero_mem hb hc hz).1, (centred hh).le⟩

theorem maximum_iff (ha : a ∈ base) (hb : b^2 ∈ base) (hc : c^2 ∈ base)
    (hz : z^2 ∈ base) :
    degree (z*(a+b+c)) = 8 ↔ a ≠ 0 ∧ Independent b c z := by
  constructor
  · intro hd
    by_contra he
    have h := (lower_degree ha hb hc hz he).2
    omega
  rintro ⟨he,h⟩
  exact octic ha he h

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.remove_coeff
#print axioms Kasumi.Impact.Envelope.Degree.nonbase_ne
#print axioms Kasumi.Impact.Envelope.Degree.share_root
#print axioms Kasumi.Impact.Envelope.Degree.lower_degree
#print axioms Kasumi.Impact.Envelope.Degree.maximum_iff
