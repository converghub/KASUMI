import ImpactEchoSlope

/-! Pair the release path symmetrically about its midpoint. The positive
part of the logarithmic slope comparison dominates its negative offset. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real

variable {a b h z : ℝ}

theorem reflect_argument (p : Range a b h) (hz : z ∈ Icc 0 h) :
    z ∈ Icc (-h) h ∧ -z ∈ Icc (-h) h :=
  ⟨⟨(neg_nonpos.mpr p.width.le).trans hz.1,hz.2⟩,
    ⟨neg_le_neg hz.2,(neg_nonpos.mpr hz.1).trans p.width.le⟩⟩

def rate (a b z : ℝ) := (b-a)*(1+z)/(2*(1-a*z)*(1-b*z))

theorem rate_ineq (p : Range a b h) (hz : z ∈ Icc 0 h) :
    (b-a)*z*(a+b+1) ≤ rate a b z - rate a b (-z) := by
  obtain ⟨hu,hv⟩ := reflect_argument p hz
  obtain ⟨ha,hb,_⟩ := domain p hu
  obtain ⟨hc,hd,_⟩ := domain p hv
  have oa := zero_lt_one.trans p.first
  have ob := oa.trans p.order
  have og := sub_pos.mpr p.order
  have oz := hz.1
  let den := (1-a*z)*(1-a*(-z))*((1-b*z)*(1-b*(-z)))
  have pos : 0 < den := mul_pos (mul_pos ha hc) (mul_pos hb hd)
  have low : den ≤ 1 := by
    have e (g : ℝ) : (1-g*z)*(1-g*(-z)) ≤ 1 := by nlinarith [sq_nonneg (g*z)]
    exact mul_le_one₀ (e a) (mul_pos hb hd).le (e b)
  have eqn : rate a b z - rate a b (-z) = (b-a)*z*(a+b+1+a*b*z^2)/den := by
    apply (eq_div_iff pos.ne').mpr
    unfold den rate
    field_simp
    ring
  rw [eqn,le_div_iff₀ pos]
  exact (mul_le_of_le_one_right (by positivity) low).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

theorem paired_deriv (p : Range a b h) (hz : z ∈ Icc 0 h) :
    HasDerivAt (fun x => ratio a b h x + ratio a b h (-x) - (b-a)*(a+b+1)*x^2/2)
      (rate a b z - rate a b (-z) - (b-a)*z*(a+b+1)) z := by
  obtain ⟨h₁,h₂⟩ := reflect_argument p hz
  have hd := (ratio_deriv p h₂).comp z (hasDerivAt_id' z).neg
  apply (((ratio_deriv p h₁).add hd).sub
    ((((hasDerivAt_id' z).pow 2).const_mul ((b-a)*(a+b+1))).div_const 2)).congr_deriv
  unfold rate
  ring

theorem paired_lower (p : Range a b h) (hz : z ∈ Icc 0 h) :
    (b-a)/2*((a+b+1)*z^2-h^2) ≤ ratio a b h z + ratio a b h (-z) := by
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) hz.2
  have he := weakInc hz.1 (fun x hx => paired_deriv p (hs hx))
    (fun x hx => sub_nonneg.mpr (rate_ineq p (hs (Ioo_subset_Icc_self hx))))
  simp only [neg_zero] at he
  nlinarith only [he,(base p).2]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.reflect_argument
#print axioms Kasumi.Impact.Echo.rate_ineq
#print axioms Kasumi.Impact.Echo.paired_deriv
#print axioms Kasumi.Impact.Echo.paired_lower
