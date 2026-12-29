import ImpactEntropicCurvature
import ImpactBands

/-! Compatibility with a noisy incident entropy flux. Reuse the
two-interval argument with minus the physical observable. Every
compatible heat lies on one of the two resulting branches. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Set Echo

variable {o : Shot} {a b c : Fluid}

theorem forward (ha : Fits o a) (hb : Fits o b) (hc : Fits o c)
    (h₁ : a.g.γ < b.g.γ) (h₂ : b.g.γ < c.g.γ) (hi : deficit o a ≤ deficit o b) :
    stiffness o * ((c.g.γ-b.g.γ)*(c.g.γ-a.g.γ)) ≤ deficit o c - deficit o a := by
  have h := physical_chord ha hb hc h₁ h₂
  unfold triple at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₁)
  linarith only [h,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (h₁.trans h₂).le)]

theorem reverse (ha : Fits o a) (hb : Fits o b) (hc : Fits o c)
    (h₁ : a.g.γ < b.g.γ) (h₂ : b.g.γ < c.g.γ) (hi : deficit o c ≤ deficit o b) :
    stiffness o * ((b.g.γ-a.g.γ)*(c.g.γ-a.g.γ)) ≤ deficit o a - deficit o c := by
  have h := physical_chord ha hb hc h₁ h₂
  unfold triple at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₂)
  linarith only [h,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (h₁.trans h₂).le)]

theorem branch_growth (ha : Fits o a) (hc : Fits o c) (h : foot o (deficit o) a c) :
    stiffness o * (c.g.γ-a.g.γ)^2 ≤ deficit o c - deficit o a := by
  rcases lt_trichotomy a.g.γ c.g.γ with hl|he|hr
  · apply full_square hl (stiffness_positive o)
    intro t ht
    have hb := Shot.fits (fills ha hc ht)
    exact forward ha hb hc ht.1 ht.2 (h _ hb (by
      rw [uIcc_of_le hl.le]; exact Ioo_subset_Icc_self ht))
  · rw [ha.unique hc he]
    simp
  rw [←neg_sub a.g.γ c.g.γ,neg_sq]
  apply full_square hr (stiffness_positive o)
  intro t ht
  have hu : a.g.γ+c.g.γ-t ∈ Ioo c.g.γ a.g.γ := by
    constructor <;> linarith only [ht.1,ht.2]
  have hb := Shot.fits (fills hc ha hu)
  have he := reverse hc hb ha hu.1 hu.2 (h _ hb (by
    rw [uIcc_of_ge hr.le]; exact Ioo_subset_Icc_self hu))
  change stiffness o * ((a.g.γ+c.g.γ-t-c.g.γ)*_) ≤ _ at he
  rw [show a.g.γ+c.g.γ-t-c.g.γ = a.g.γ-t by ring] at he
  exact he

theorem entropy_valley (o : Shot) : Valley o (deficit o) (stiffness o) := by
  refine ⟨stiffness_positive o,?_,fun _ _ ha hc => branch_growth ha hc⟩
  intro u v w hu hv hw hl hr
  have hp := mul_pos (stiffness_positive o) (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr))
  have e := (lt_add_of_pos_right _ hp).trans_le (physical_middle hu hv hw hl hr)
  rw [deficit,deficit,deficit,lt_max_iff,neg_lt_neg_iff,neg_lt_neg_iff]
  exact min_lt_iff.mp e

def compatible (o : Shot) (s ε : ℝ) :=
  {g | ∃ a, Fits o a ∧ a.g.γ = g ∧ |a.production o.d-s| ≤ ε}

def branch (o : Shot) (s ε : ℝ) (inc : Bool) := band o (deficit o) (-s) ε inc

theorem two_bands (o : Shot) (s ε : ℝ) :
    compatible o s ε = branch o s ε false ∪ branch o s ε true ∧
    (∀ i, OrdConnected (branch o s ε i)) ∧
    (∀ i, ∀ x ∈ branch o s ε i, ∀ y ∈ branch o s ε i,
      |y-x| ≤ spectralWidth (stiffness o) ε ∧
      |o.loss y-o.loss x| ≤ o.breadth (spectralWidth (stiffness o) ε)) := by
  have v := entropy_valley o
  refine ⟨?_,interval v (-s) ε,fun _ _ hx _ hy => band_width v hx hy⟩
  rw [branch,branch,←partition v]
  simp only [compatible,candidates,deficit,neg_sub_neg,abs_sub_comm s]

theorem at_most_two (ha : Fits o a) (hb : Fits o b) (hc : Fits o c)
    (hl : a.production o.d = b.production o.d) (hr : a.production o.d = c.production o.d) :
    a = b ∨ a = c ∨ b = c :=
  no_third (entropy_valley o) ha hb hc (congrArg Neg.neg hl) (congrArg Neg.neg hr)

theorem exact_fibre (ha : Fits o a) (hb : Fits o b) (hne : a ≠ b)
    (he : a.production o.d = b.production o.d) :
    {c | Fits o c ∧ c.production o.d = a.production o.d} = {a,b} := by
  ext c
  simp only [mem_setOf_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hc,h⟩
    rcases (at_most_two ha hb hc he h.symm).resolve_left hne with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨ha,rfl⟩
  exact ⟨hb,he.symm⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.forward
#print axioms Kasumi.Impact.Entropic.reverse
#print axioms Kasumi.Impact.Entropic.branch_growth
#print axioms Kasumi.Impact.Entropic.entropy_valley
#print axioms Kasumi.Impact.Entropic.two_bands
#print axioms Kasumi.Impact.Entropic.at_most_two
#print axioms Kasumi.Impact.Entropic.exact_fibre
