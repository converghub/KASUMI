import ImpactQuadraticExtension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Real.Irrational

/-! A real quadratic step over an arbitrary real number field. No assumption of independence is needed for the upper bound. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

abbrev FieldQ := IntermediateField ℚ ℝ
abbrev base : FieldQ := ⊥

variable {K L : FieldQ} {a b x y z : ℝ}

theorem rat_mem (K : FieldQ) (q : ℚ) : (q:ℝ) ∈ K := by
  simpa using K.algebraMap_mem q

theorem rat_iff {x : ℝ} : x ∈ base ↔ ∃ q : ℚ, (q:ℝ) = x := by
  rw [base,mem_bot]
  simp [Set.mem_range]

def Span (K : FieldQ) (x y : ℝ) := ∃ a ∈ K, ∃ b ∈ K, y = a+b*x

theorem into (x : ℝ) (h : y ∈ K) : Span K x y := ⟨y,h,0,K.zero_mem,by ring⟩

theorem span_inv (hx : x^2 ∈ K) (h : Span K x y) : Span K x y⁻¹ := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  by_cases hz : a+b*x = 0
  · rw [hz,inv_zero]
    exact into x K.zero_mem
  by_cases ht : a-b*x = 0
  · rw [show a+b*x = a+a by linarith]
    exact into x (K.inv_mem (K.add_mem ha ha))
  have hn : a^2-b^2*x^2 ≠ 0 := by
    rw [show a^2-b^2*x^2 = (a+b*x)*(a-b*x) by ring]
    exact mul_ne_zero hz ht
  have hu := K.sub_mem (K.pow_mem ha 2) (K.mul_mem (K.pow_mem hb 2) hx)
  refine ⟨_,K.div_mem ha hu,_,K.div_mem (K.neg_mem hb) hu,?_⟩
  rw [div_mul_eq_mul_div,← add_div]
  apply (eq_div_iff hn).mpr
  rw [show a^2-b^2*x^2 = (a+b*x)*(a-b*x) by ring,inv_mul_cancel_left₀ hz]
  ring

def step (K : FieldQ) (x : ℝ) (hx : x^2 ∈ K) : FieldQ where
  carrier := Span K x
  algebraMap_mem' q := into x (K.algebraMap_mem q)
  zero_mem' := into x K.zero_mem
  one_mem' := into x K.one_mem
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨_,K.add_mem ha hc,_,K.add_mem hb hd,by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨_,K.add_mem (K.mul_mem ha hc) (K.mul_mem (K.mul_mem hb hd) hx),
      _,K.add_mem (K.mul_mem ha hd) (K.mul_mem hb hc),by ring⟩
  inv_mem' _ := span_inv hx

theorem incl (hx : x^2 ∈ K) : K ≤ step K x hx := fun _ ha => into x ha

theorem self (hx : x^2 ∈ K) : x ∈ step K x hx := ⟨0,K.zero_mem,1,K.one_mem,by ring⟩

theorem step_le (hx : x^2 ∈ K) (h : K ≤ L) (hs : x ∈ L) : step K x hx ≤ L := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact L.add_mem (h ha) (L.mul_mem (h hb) hs)

theorem twice_mem (K : FieldQ) : (2:ℝ) ∈ K := by simpa using rat_mem K 2

theorem recover (hx : a+b*x ∈ K) (ha : a ∈ K) (hb : b ∈ K) (hne : b ≠ 0) : x ∈ K := by
  have he : x = ((a+b*x)-a)/b := by field_simp
  rw [he]
  exact K.div_mem (K.sub_mem hx ha) hb

theorem square_descent (hx : x^2 ∈ K) (hy : y^2 ∈ K) (hxy : y ∈ step K x hx) :
    y ∈ K ∨ y*x ∈ K := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hxy
  by_cases h : a = 0
  · right
    rw [h,zero_add,mul_assoc,←sq]
    exact K.mul_mem hb hx
  left
  apply recover (a := a^2+b^2*x^2) (b := 2*a) (x := a+b*x) _ _ _ (mul_ne_zero two_ne_zero h)
  · rw [show a^2+b^2*x^2+2*a*(a+b*x) = (a+b*x)^2+2*a^2 by ring]
    exact K.add_mem hy (K.mul_mem (twice_mem K) (K.pow_mem ha 2))
  · exact K.add_mem (K.pow_mem ha 2) (K.mul_mem (K.pow_mem hb 2) hx)
  exact K.mul_mem (twice_mem K) ha

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.rat_mem
#print axioms Kasumi.Impact.Envelope.Degree.rat_iff
#print axioms Kasumi.Impact.Envelope.Degree.into
#print axioms Kasumi.Impact.Envelope.Degree.span_inv
#print axioms Kasumi.Impact.Envelope.Degree.incl
#print axioms Kasumi.Impact.Envelope.Degree.self
#print axioms Kasumi.Impact.Envelope.Degree.step_le
#print axioms Kasumi.Impact.Envelope.Degree.twice_mem
#print axioms Kasumi.Impact.Envelope.Degree.recover
#print axioms Kasumi.Impact.Envelope.Degree.square_descent
