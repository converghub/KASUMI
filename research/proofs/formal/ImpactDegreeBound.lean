import ImpactDegreeContrast

/-! Upper bounds for any pair of rational or quadratic endpoints and a square-root mass flux. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

def AtMost (n : ℕ) (x : ℝ) := IsIntegral ℚ x ∧ degree x ≤ n

def Binomial (x : ℝ) := ∃ a ∈ base, ∃ b : ℝ, b^2 ∈ base ∧ x = a+b

theorem rr {x : ℝ} : x ∈ Quadratic.rationals ↔ x ∈ base :=
  Quadratic.rational_iff.trans rat_iff.symm

theorem binomial {r : Quote} (h : Quadratic.OneRoot Quadratic.rationals x r) :
    Binomial x := by
  obtain ⟨d,hd,hp,⟨a,ha,b,hb,rfl⟩,_⟩ := h
  refine ⟨a,rr.mp ha,b*Real.sqrt d,?_,rfl⟩
  rw [mul_pow,Real.sq_sqrt hp]
  exact base.mul_mem (base.pow_mem (rr.mp hb) 2) (rr.mp hd)

theorem affine_binomial (ha : a ∈ base) (hb : b ∈ base) (hx : Binomial x) :
    Binomial (a+b*x) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := hx
  refine ⟨_,base.add_mem ha (base.mul_mem hb hp),b*q,?_,by ring⟩
  rw [mul_pow]
  exact base.mul_mem (base.pow_mem hb 2) hq

theorem bound_step [FiniteDimensional ℚ K] (hx : x^2 ∈ K)
    (hy : y ∈ step K x hx) (n : ℕ) (h : finrank ℚ K ≤ n) : AtMost (2*n) y := by
  letI := finite_step hx
  exact ⟨integral hy,(degree_le hy).trans ((at_most hx).trans (Nat.mul_le_mul_left 2 h))⟩

theorem bound_one (hx : Binomial x) : AtMost 2 x := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  have h := (step base b hb).add_mem (incl hb ha) (self hb)
  exact bound_step hb h 1 IntermediateField.finrank_bot.le

theorem bound_two (hx : Binomial x) (hy : Binomial y) : AtMost 4 (x+y) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  obtain ⟨p,hp,c,hc,rfl⟩ := hy
  let K := step base b hb
  have hck : c^2 ∈ K := incl hb hc
  let L := step K c hck
  letI := finite_step hb
  have hv : a+b+(p+c) ∈ L := L.add_mem (incl hck (K.add_mem (incl hb ha) (self hb)))
    (L.add_mem (incl hck (incl hb hp)) (self hck))
  have hk := at_most hb
  rw [IntermediateField.finrank_bot] at hk
  exact bound_step hck hv 2 hk

theorem root_factor (hx : Binomial x) (hz : z^2 ∈ base) : AtMost 4 (z*x) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  have h1 : Binomial (z*a) := by
    refine ⟨0,base.zero_mem,z*a,?_,by ring⟩
    rw [mul_pow]
    exact base.mul_mem hz (base.pow_mem ha 2)
  have h2 : Binomial (z*b) := by
    refine ⟨0,base.zero_mem,z*b,?_,by ring⟩
    rw [mul_pow]
    exact base.mul_mem hz hb
  rw [mul_add]
  exact bound_two h1 h2

theorem bound_three (ha : a ∈ base) (hb : b^2 ∈ base) (hc : c^2 ∈ base)
    (hz : z^2 ∈ base) : AtMost 8 (z*(a+b+c)) := by
  let K := step base b hb
  have hck : c^2 ∈ K := incl hb hc
  let L := step K c hck
  have hzl : z^2 ∈ L := incl hck (incl hb hz)
  let N := step L z hzl
  letI := finite_step hb
  letI := finite_step hck
  have hab : a+b ∈ K := K.add_mem (incl hb ha) (self hb)
  have hs : a+b+c ∈ L := L.add_mem (incl hck hab) (self hck)
  have hv : z*(a+b+c) ∈ N := N.mul_mem (self hzl) (incl hzl hs)
  have hu := (at_most hck).trans (Nat.mul_le_mul_left _ (at_most hb))
  rw [base,IntermediateField.finrank_bot] at hu
  exact bound_step hzl hv 4 hu

theorem bound_rate (hx : Binomial x) (hy : Binomial y) (hz : z^2 ∈ base) :
    AtMost 8 (z*(x+y)) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  obtain ⟨p,hp,c,hc,rfl⟩ := hy
  rw [show a+b+(p+c) = a+p+b+c by ring]
  exact bound_three (base.add_mem ha hp) hb hc hz

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.rr
#print axioms Kasumi.Impact.Envelope.Degree.binomial
#print axioms Kasumi.Impact.Envelope.Degree.affine_binomial
#print axioms Kasumi.Impact.Envelope.Degree.bound_step
#print axioms Kasumi.Impact.Envelope.Degree.bound_one
#print axioms Kasumi.Impact.Envelope.Degree.bound_two
#print axioms Kasumi.Impact.Envelope.Degree.root_factor
#print axioms Kasumi.Impact.Envelope.Degree.bound_three
#print axioms Kasumi.Impact.Envelope.Degree.bound_rate
