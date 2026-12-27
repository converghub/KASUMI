import CubicWindowRoot

/-! Three endpoint inequalities certify the optimum and uniquely recover both nonconstant lower coefficients. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

theorem contact_shape (hu : Contact h u) :
    choiceD h (crest u)=shoulder u := by
  have hh := hu.1.trans_le hu.2.1
  have he := sub_eq_zero.mp hu.2.2.2
  rw [choiceD,he,descent,mul_div_cancel_left₀ _ hh.ne',sub_add_cancel]

theorem contact_budget (hu : Contact h u) (hh : h≤1/2) :
    Budget (cubicCurve (shoulder u)) 1 h (crest u) := by
  rw [←contact_shape hu]
  apply build_short (hu.1.trans_le hu.2.1) hh
  intro s hs
  rw [contact_shape hu]
  exact crest_highest hu.2.2.1 (by linarith only [hs.2,hh])

theorem contact_floor (hu : Contact h u) (hh : h≤1/2) (ha : Offered 2 h A) :
    crest u≤A := by
  obtain ⟨p,hp,hb⟩ := ha
  have ht : h≤1 := by linarith only [hh]
  rcases le_total (shape p) (shoulder u) with he|he
  · rw [←crest_value]
    exact (curve_anti he hu.1.le).trans (boundary_forced hp hb ht _ ⟨hu.1.le,hu.2.1⟩)
  have h₀ := hu.1.le.trans hu.2.1
  rw [sub_eq_zero.mp hu.2.2.2]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right he _) h₀).trans (center_forced hp hb h₀ ht)

theorem contact_optimal (hu : Contact h u) (hh : h≤1/2) :
    IsLeast {A : ℝ | Offered 2 h A} (crest u) :=
  ⟨⟨_,cubic_monic _,contact_budget hu hh⟩,fun _ ha => contact_floor hu hh ha⟩

theorem force_shape (hu : Contact h u) (hh : h≤1/2) (hp : Lobe.admissible 2 p)
    (hb : Budget p 1 h (crest u)) : shape p=shoulder u := by
  have ht : h≤1 := by linarith only [hh]
  refine le_antisymm ((shape_forced hp hb (hu.1.trans_le hu.2.1) ht).trans_eq
    (contact_shape hu)) ?_
  have he := boundary_forced hp hb ht _ ⟨hu.1.le,hu.2.1⟩
  rw [←crest_value] at he
  unfold curve at he
  apply le_of_mul_le_mul_right _ hu.1
  linarith only [he]

theorem force_center (hu : Contact h u) (hh : h≤1/2) (hp : Lobe.admissible 2 p)
    (hb : Budget p 1 h (crest u)) : p.coeff 2+3/2=0 := by
  have he := force_shape hu hh hp hb
  have ht : u≤1 := by linarith only [hu.2.2.1]
  have h₁ := (abs_le.mp (hb 0 u le_rfl hu.1.le ht (by simpa using hu.2.1))).2
  have h₂ := (abs_le.mp (hb (1-u) 1 (sub_nonneg.mpr ht) (sub_le_self _ hu.1.le)
    le_rfl (by simpa using hu.2.1))).2
  have ha := endpoint_pair hp u
  rw [he,crest_value] at ha
  have hc : p.eval u-p.eval 0=crest u := by linarith only [ha,h₁,h₂]
  rw [decompose_cubic hp,decompose_cubic hp,he,crest_value,
    show curve (shoulder u) 0=0 by simp [curve]] at hc
  have h₀ : u^2-u≠0 := by
    have hs := mul_pos hu.1 (show 0<1-u by linarith only [hu.2.2.1])
    exact ne_of_lt (by linarith only [hs])
  exact (mul_eq_zero.mp (show (p.coeff 2+3/2)*(u^2-u)=0 by
    linarith only [hc])).resolve_right h₀

theorem contact_family (hu : Contact h u) (hh : h≤1/2) (hp : Lobe.admissible 2 p) :
    Budget p 1 h (crest u) ↔ ∃ c : ℝ, p=cubicCurve (shoulder u)+C c := by
  constructor
  · intro hb
    refine ⟨_,show p=cubicCurve (shoulder u)+C (p.coeff 0) from ?_⟩
    apply Polynomial.funext
    intro x
    rw [decompose_cubic hp,force_shape hu hh hp hb,force_center hu hh hp hb,zero_mul,add_zero,
      eval_add,eval_curve,eval_C]
  rintro ⟨c,rfl⟩
  rw [budget_const]
  exact contact_budget hu hh

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.contact_shape
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.contact_budget
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.contact_floor
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.contact_optimal
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.force_shape
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.force_center
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.contact_family
