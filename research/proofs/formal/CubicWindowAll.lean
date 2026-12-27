import CubicWindowBalanced

/-! The three regimes cover every positive width, with no upper restriction. Each minimum is attained and every optimizer differs from the stated one by a constant. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

theorem terminal : Contact (1/2) (1/4) := by
  norm_num [Contact,excess,crest,descent,shoulder]

theorem long_family (hh : 1/2≤h) (hp : Lobe.admissible 2 p) :
    Budget p 1 h (1/16) ↔ ∃ c : ℝ, p=cubicCurve (3/16)+C c := by
  constructor
  · intro hb
    have ht := (contact_family terminal le_rfl hp).mp
    rw [show crest (1/4)=1/16 by norm_num [crest],show shoulder (1/4)=3/16 by
      norm_num [shoulder]] at ht
    exact ht (budget_down hb hh)
  rintro ⟨c,rfl⟩
  rw [budget_const]
  exact broad_budget _

def CompleteAt (h A : ℝ) (p : ℝ[X]) :=
  Lobe.admissible 2 p ∧ Budget p 1 h A ∧ IsLeast {v : ℝ | Offered 2 h v} A ∧
    ∀ q, Lobe.admissible 2 q → (Budget q 1 h A ↔ ∃ c : ℝ, q=p+C c)

theorem first_regime (hh : 0<h) (he : h≤transition) :
    CompleteAt h (amount 2 h) (design 2 h) := by
  have hv := before hh he
  exact ⟨design_monic (by decide) hv.1,(designed_iff (by decide) hv.1).mpr hv,
    optimal (by decide) hv,fun _ hp => by
      rw [exact_family (by decide) hv.1 hp,and_iff_right hv]⟩

theorem middle_regime (he : transition≤h) (hh : h≤1/2) :
    (∃! u, Contact h u) ∧ ∀ u, Contact h u → CompleteAt h (crest u) (cubicCurve (shoulder u)) :=
  ⟨balanced he hh,fun _ hu => ⟨cubic_monic _,contact_budget hu hh,contact_optimal hu hh,
    fun _ hp => contact_family hu hh hp⟩⟩

theorem final_regime (hh : 1/2≤h) : CompleteAt h (1/16) (cubicCurve (3/16)) :=
  ⟨cubic_monic _,broad_budget _,broad_minimal hh,fun _ hp => long_family hh hp⟩

theorem all_widths (hh : 0<h) : ∃ A p, CompleteAt h A p := by
  rcases le_total h transition with he|he
  · exact ⟨_,_,first_regime hh he⟩
  rcases le_total h (1/2) with ht|ht
  · obtain ⟨u,hu,_⟩ := (middle_regime he ht).1
    exact ⟨_,_,(middle_regime he ht).2 _ hu⟩
  exact ⟨_,_,final_regime ht⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.terminal
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.long_family
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.first_regime
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.middle_regime
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.final_regime
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.all_widths
