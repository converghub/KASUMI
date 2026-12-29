import ImpactDegreePrimitive

/-! Two independent terms give a quartic contrast. Multiplication by a third radical gives degree eight exactly when the rational part does not cancel. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

structure Independent (b c z : ℝ) : Prop where
  b2 : b^2 ∈ base
  c2 : c^2 ∈ base
  z2 : z^2 ∈ base
  b1 : b ∉ base
  c1 : c ∉ base
  z1 : z ∉ base
  cb : c*b ∉ base
  zb : z*b ∉ base
  zc : z*c ∉ base
  zcb : z*c*b ∉ base

theorem quartic (ha : a ∈ base) (hb : b^2 ∈ base) (hc : c^2 ∈ base)
    (h1 : b ∉ base) (h2 : c ∉ base) (h3 : c*b ∉ base) :
    degree (a+b+c) = 4 := by
  let K := step base b hb
  have hck : c^2 ∈ K := incl hb hc
  let L := step K c hck
  obtain ⟨hn,hd⟩ := all_products hb hc h1 h2 h3
  letI := finite_step hb
  letI := finite_step hck
  have he : a+b+c ∈ L := L.add_mem
    (incl hck (K.add_mem (incl hb ha) (self hb))) (self hck)
  have hh : b+c ≠ 0 := no_cancellation (self hb) hn
  refine (degree_eq he ?_).trans hd
  intro M hM
  have hm : base ≤ M := bot_le
  have hs : b+c ∈ M := by
    rw [show b+c = a+b+c-a by ring]
    exact M.sub_mem hM (hm ha)
  obtain ⟨hb',hc'⟩ := both_roots (hm hb) (hm hc) hs hh
  exact step_le hck (step_le hb hm hb') hc'

theorem remaining (h : Independent b c z) :
    z ∉ step (step base b h.b2) c (incl h.b2 h.c2) := by
  intro hz
  rcases square_descent (incl h.b2 h.c2) (incl h.b2 h.z2) hz with he|he
  · exact (square_descent h.b2 h.z2 he).elim h.z1 h.zb
  have hp : (z*c)^2 ∈ base := by rw [mul_pow]; exact base.mul_mem h.z2 h.c2
  exact (square_descent h.b2 hp he).elim h.zc h.zcb

theorem octic (ha : a ∈ base) (ha' : a ≠ 0) (h : Independent b c z) :
    degree (z*(a+b+c)) = 8 := by
  let K := step base b h.b2
  have hck : c^2 ∈ K := incl h.b2 h.c2
  let L := step K c hck
  have hzl : z^2 ∈ L := incl hck (incl h.b2 h.z2)
  let N := step L z hzl
  obtain ⟨hn,hd⟩ := all_products h.b2 h.c2 h.b1 h.c1 h.cb
  letI := finite_step h.b2
  letI := finite_step hck
  letI := finite_step hzl
  have hab : a+b ∈ K := K.add_mem (incl h.b2 ha) (self h.b2)
  have hs : a+b+c ∈ L := L.add_mem (incl hck hab) (self hck)
  have hv : z*(a+b+c) ∈ N := N.mul_mem (self hzl) (incl hzl hs)
  have hz : z ≠ 0 := fun e => h.z1 (e.symm ▸ base.zero_mem)
  have hh : b+c ≠ 0 := no_cancellation (self h.b2) hn
  have hy := no_cancellation hab hn
  have hout : (a+b+c)^2 ∉ base :=
    fun hu => square_out hab (no_cancellation ha h.b1) hn hck (incl h.b2 hu)
  have h8 : finrank ℚ N = 8 := (twice hzl (remaining h)).trans (by rw [hd])
  refine (degree_eq hv ?_).trans h8
  intro M hM
  have hm : base ≤ M := bot_le
  have hy2 : (a+b+c)^2 ∈ M := by
    apply (scaled_iff (hm h.z2) (pow_ne_zero 2 hz)).mp
    have e : (z*(a+b+c))^2 = z^2*(a+b+c)^2 := mul_pow _ _ _
    exact e ▸ M.pow_mem hM 2
  have hw := recover_sum hy2 hout ha ha' h.b2 h.c2
  have hs' : b+c ∈ M := by
    rw [show b+c = a+b+c-a by ring]
    exact M.sub_mem hw (hm ha)
  obtain ⟨hb',hc'⟩ := both_roots (hm h.b2) (hm h.c2) hs' hh
  have hz' : z ∈ M := by
    simpa only [mul_div_cancel_right₀ _ hy] using M.div_mem hM hw
  exact step_le hzl (step_le hck (step_le h.b2 hm hb') hc') hz'

theorem centred (h : Independent b c z) : degree (z*(b+c)) = 4 := by
  have hz : z ≠ 0 := fun e => h.z1 (e.symm ▸ base.zero_mem)
  have h1 : (z*b)^2 ∈ base := by rw [mul_pow];exact base.mul_mem h.z2 h.b2
  have h2 : (z*c)^2 ∈ base := by rw [mul_pow];exact base.mul_mem h.z2 h.c2
  have h3 : z*c*(z*b) ∉ base := by
    rw [show z*c*(z*b) = z^2*(c*b) by ring,scaled_iff h.z2 (pow_ne_zero 2 hz)]
    exact h.cb
  simpa only [mul_add,zero_add] using quartic base.zero_mem h1 h2 h.zb h.zc h3

theorem degree_split (ha : a ∈ base) (h : Independent b c z) :
    degree (z*(a+b+c)) = if a = 0 then 4 else 8 := by
  split
  next he => rw [he,zero_add]; exact centred h
  next he => exact octic ha he h

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.quartic
#print axioms Kasumi.Impact.Envelope.Degree.remaining
#print axioms Kasumi.Impact.Envelope.Degree.octic
#print axioms Kasumi.Impact.Envelope.Degree.centred
#print axioms Kasumi.Impact.Envelope.Degree.degree_split
