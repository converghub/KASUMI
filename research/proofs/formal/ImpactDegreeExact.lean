import ImpactDegreeShock
import ImpactDegreeRoots

/-! Sharp degrees of the endpoints as well as their optimal estimation and error. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

theorem quadratic (ha : a ∈ base) (hb : b^2 ∈ base) (h : b ∉ base) :
    degree (a+b) = 2 := by
  let K := step base b hb
  letI := finite_step hb
  have he : a+b ∈ K := K.add_mem (incl hb ha) (self hb)
  have hd : finrank ℚ K = 2 := by rw [twice hb h,base,IntermediateField.finrank_bot]
  refine (degree_eq he ?_).trans hd
  intro M hM
  have hm : base ≤ M := bot_le
  exact step_le hb hm (by simpa using M.sub_mem hM (hm ha))

theorem rate_quartic (ha : a ∈ base) (ha' : a ≠ 0) (hb : b^2 ∈ base)
    (hz : z^2 ∈ base) (h1 : b ∉ base) (h2 : z ∉ base) (h3 : z*b ∉ base) :
    degree (z*(a+b)) = 4 := by
  have h4 : (z*a)^2 ∈ base := by rw [mul_pow];exact base.mul_mem hz (base.pow_mem ha 2)
  have h5 : (z*b)^2 ∈ base := by rw [mul_pow];exact base.mul_mem hz hb
  have h6 : z*a ∉ base := fun e => h2 (remove_coeff ha ha' e)
  have h7 : z*b*(z*a) ∉ base := by
    rw [show z*b*(z*a) = z^2*(a*b) by ring,scaled_iff hz (pow_ne_zero 2 (nonbase_ne h2)),
      scaled_iff ha ha']
    exact h1
  simpa only [mul_add,zero_add] using quartic base.zero_mem h4 h5 h6 h3 h7

structure Exact (x y : ℝ) (k n : ℕ) : Prop where
  left : degree x = k
  right : degree y = k
  mid : degree (Mid x y) = n
  rad : degree (Rad x y) = n

theorem realized (ha : a ∈ base) (hx : x ∈ base) (ha' : a ≠ 0) (hx' : x ≠ 0)
    (h1 : a+x ≠ 0) (h2 : x-a ≠ 0) (h : Independent b c z) :
    Exact (a+b) (x+c) 2 4 ∧ Exact (z*(a+b)) (z*(x+c)) 4 8 := by
  have hp : (1/2:ℝ) ∈ base := base.div_mem base.one_mem (twice_mem base)
  have hp' : (1/2:ℝ) ≠ 0 := by norm_num
  have hm := independent_scale h hp hp base.one_mem hp' hp' one_ne_zero
  have hr := independent_scale h (base.neg_mem hp) hp base.one_mem (neg_ne_zero.mpr hp') hp' one_ne_zero
  have h3 := base.div_mem (base.add_mem ha hx) (twice_mem base)
  have h4 := base.div_mem (base.sub_mem hx ha) (twice_mem base)
  have h5 : Mid (a+b) (x+c) = (a+x)/2+(1/2)*b+(1/2)*c := by unfold Mid;ring
  have h6 : Rad (a+b) (x+c) = (x-a)/2+(-(1/2))*b+(1/2)*c := by unfold Rad;ring
  refine ⟨⟨quadratic ha h.b2 h.b1,quadratic hx h.c2 h.c1,?_,?_⟩,
    ⟨rate_quartic ha ha' h.b2 h.z2 h.b1 h.z1 h.zb,
      rate_quartic hx hx' h.c2 h.z2 h.c1 h.z1 h.zc,?_,?_⟩⟩
  · rw [h5]
    exact quartic h3 hm.b2 hm.c2 hm.b1 hm.c1 hm.cb
  · rw [h6]
    exact quartic h4 hr.b2 hr.c2 hr.b1 hr.c1 hr.cb
  · rw [show Mid (z*(a+b)) (z*(x+c)) = 1*z*Mid (a+b) (x+c) by unfold Mid;ring,h5]
    exact octic h3 (div_ne_zero h1 two_ne_zero) hm
  rw [show Rad (z*(a+b)) (z*(x+c)) = 1*z*Rad (a+b) (x+c) by unfold Rad;ring,h6]
  exact octic h4 (div_ne_zero h2 two_ne_zero) hr

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.quadratic
#print axioms Kasumi.Impact.Envelope.Degree.rate_quartic
#print axioms Kasumi.Impact.Envelope.Degree.realized
