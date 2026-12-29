import ImpactDegreeStep

/-! Recovery of the two independent radicals from the square of a non-centred contrast. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

theorem no_cancellation (ha : a ∈ K) (hb : b ∉ K) : a+b ≠ 0 := by
  intro he
  exact hb (by rw [show b = -a by linarith]; exact K.neg_mem ha)

theorem scaled_iff (ha : a ∈ K) (hne : a ≠ 0) : a*b ∈ K ↔ b ∈ K := by
  refine ⟨fun h => ?_,K.mul_mem ha⟩
  simpa only [mul_div_cancel_left₀ _ hne] using K.div_mem h ha

theorem both_roots (hb : b^2 ∈ K) (hc : c^2 ∈ K)
    (h : b+c ∈ K) (hne : b+c ≠ 0) : b ∈ K ∧ c ∈ K := by
  have hd : b-c ∈ K := by
    rw [show b-c = (b^2-c^2)/(b+c) from (eq_div_iff hne).mpr (by ring)]
    exact K.div_mem (K.sub_mem hb hc) h
  have he : b ∈ K := by
    rw [show b = ((b+c)+(b-c))/2 by ring]
    exact K.div_mem (K.add_mem h hd) (twice_mem K)
  exact ⟨he,by simpa using K.sub_mem h he⟩

theorem square_out (ha : a ∈ K) (h0 : a ≠ 0) (hb : b ∉ K) (h2 : b^2 ∈ K) :
    (a+b)^2 ∉ K := by
  intro h
  apply hb
  apply recover (a := a^2+b^2) (b := 2*a) _ (K.add_mem (K.pow_mem ha 2) h2)
    (K.mul_mem (twice_mem K) ha) (mul_ne_zero two_ne_zero h0)
  have e : a^2+b^2+2*a*b = (a+b)^2 := by ring
  exact e.symm ▸ h

theorem recover_sum (h : (a+b+c)^2 ∈ K) (hn : (a+b+c)^2 ∉ base)
    (ha : a ∈ base) (ha' : a ≠ 0) (hb : b^2 ∈ base) (hc : c^2 ∈ base) :
    a+b+c ∈ K := by
  let z := a+b+c
  let w := z^2 + a^2 - b^2 - c^2
  have hw : w ≠ 0 := by
    intro he
    apply hn
    have hz : (a+b+c)^2 = b^2+c^2-a^2 := by dsimp [w,z] at he;linarith
    rw [hz]
    exact base.sub_mem (base.add_mem hb hc) (base.pow_mem ha 2)
  have hK : base ≤ K := bot_le
  have h4 : (4:ℝ) ∈ K := by simpa using rat_mem K 4
  have hw' : w ∈ K := K.sub_mem (K.sub_mem (K.add_mem h (K.pow_mem (hK ha) 2))
    (hK hb)) (hK hc)
  have e : 4*a*w*z = w^2+4*a^2*z^2-4*b^2*c^2 := by unfold w z; ring
  apply (scaled_iff (K.mul_mem (K.mul_mem h4 (hK ha)) hw')
    (mul_ne_zero (mul_ne_zero (by norm_num) ha') hw)).mp
  rw [show 4*a*w*(a+b+c) = _ from e]
  exact K.sub_mem (K.add_mem (K.pow_mem hw' 2) (K.mul_mem (K.mul_mem h4
      (K.pow_mem (hK ha) 2)) h)) (K.mul_mem (K.mul_mem h4 (hK hb)) (hK hc))

theorem all_products (hb : b^2 ∈ base) (hc : c^2 ∈ base)
    (h1 : b ∉ base) (h2 : c ∉ base) (h3 : c*b ∉ base) :
    c ∉ step base b hb ∧ finrank ℚ (step (step base b hb) c (incl hb hc)) = 4 := by
  have hn : c ∉ step base b hb := fun h => (square_descent hb hc h).elim h2 h3
  letI := finite_step hb
  refine ⟨hn,?_⟩
  rw [twice _ hn,twice hb h1,base,IntermediateField.finrank_bot]

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.no_cancellation
#print axioms Kasumi.Impact.Envelope.Degree.scaled_iff
#print axioms Kasumi.Impact.Envelope.Degree.both_roots
#print axioms Kasumi.Impact.Envelope.Degree.square_out
#print axioms Kasumi.Impact.Envelope.Degree.recover_sum
#print axioms Kasumi.Impact.Envelope.Degree.all_products
