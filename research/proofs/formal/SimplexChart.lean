import SimplexSecant

/-! A single differentiable inverse works on an open neighborhood of
the entire physical cell. This is an intra-element result. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Filter
open scoped Topology

variable {F u : Field I} {A : Tensor I} {Z : Scalar I}

def simplexSet (I : Type) [Fintype I] : Set (Pt I) := {x | Inside x}

omit [DecidableEq I] in
theorem simplex_convex (I : Type) [Fintype I] : Convex ℝ (simplexSet I) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  have h := add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  simp only [slack,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum] at h ⊢
  linarith

omit [DecidableEq I] in
theorem simplex_compact (I : Type) [Fintype I] : IsCompact (simplexSet I) := by
  have hs : Continuous (slack (I := I)) := continuous_const.sub
    (continuous_finset_sum _ (fun i _ => continuous_apply i))
  refine (isCompact_Icc (a := (0 : Pt I)) (b := 1)).of_isClosed_subset ?_ ?_
  · exact (isClosed_Ici (a := (0 : Pt I))).inter (isClosed_le continuous_const hs)
  · intro x hx
    refine ⟨hx.1,fun i => ?_⟩
    exact (single_le_sum (f := x) (fun i _ => hx.1 i) (mem_univ i)).trans
      (sub_nonneg.mp hx.2)

theorem admissible_domain (g : Geometry F A Z) (hz : ∀ x, Inside x → 0 < Z x) :
    ∃ S : Set (Pt I), IsOpen S ∧ Convex ℝ S ∧ simplexSet I ⊆ S ∧
      (∀ x ∈ S, 0 < Z x) ∧ Set.InjOn (point F) S := by
  obtain ⟨δ,hδ,h⟩ := (simplex_compact I).exists_thickening_subset_open
    (isOpen_lt continuous_const (poly_contDiff g.determinant).continuous)
    (show simplexSet I ⊆ {x | 0 < Z x} from fun {x} hx => hz x hx)
  have hc := (simplex_convex I).thickening δ
  exact ⟨_,Metric.isOpen_thickening,hc,Metric.self_subset_thickening hδ _,
    fun _ hx => h hx,injective_convex g hc (fun x hx => (show 0 < Z x from h hx).ne')⟩

def ChartOn (F : Field I) (G : Pt I → Pt I) (S : Set (Pt I)) :=
  Set.LeftInvOn G (point F) S ∧
  ∀ x ∈ S, DifferentiableAt ℝ G (point F x) ∧
    (∀ᶠ z in 𝓝 (point F x), point F (G z) = z)

theorem single_chart (g : Geometry F A Z) (hz : ∀ x, Inside x → 0 < Z x) :
    ∃ (S : Set (Pt I)) (G : Pt I → Pt I), IsOpen S ∧ simplexSet I ⊆ S ∧
      (∀ x ∈ S, 0 < Z x) ∧ ChartOn F G S := by
  obtain ⟨S,hS,_,hsub,hpos,hi⟩ := admissible_domain g hz
  let G := Function.invFunOn (point F) S
  have hleft : Set.LeftInvOn G (point F) S := hi.leftInvOn_invFunOn
  refine ⟨S,G,hS,hsub,hpos,hleft,fun x hx => ?_⟩
  obtain ⟨L,hL,hl,_,hr⟩ := chart g (hpos x hx).ne'
  have hin : ∀ᶠ z in 𝓝 (point F x), L z ∈ S :=
    hL.continuousAt.eventually (hS.eventually_mem (by rwa [hl]))
  have he : G =ᶠ[𝓝 (point F x)] L := (hin.and hr).mono fun z h => by
    have hv := hleft h.1
    rwa [h.2] at hv
  refine ⟨hL.congr_of_eventuallyEq he,?_⟩
  exact (he.and hr).mono fun z h => by rw [h.1,h.2]

theorem field_on_cell (g : Geometry F A Z) (hz : ∀ x, Inside x → 0 < Z x)
    (hu : ∀ x, Inside x → ∀ j, DifferentiableAt ℝ (u j) x) :
    ∃ U, ∀ x, Inside x → Represents F u U x := by
  obtain ⟨S,G,hS,hsub,_,hl,hr⟩ := single_chart g hz
  refine ⟨fun j => u j ∘ G,fun x hx => ⟨fun j => ?_,fun j => ?_⟩⟩
  · exact DifferentiableAt.comp _ (by rw [hl (hsub hx)]; exact hu x hx j) (hr x (hsub hx)).1
  · exact (hS.eventually_mem (hsub hx)).mono fun y hy => by simp only [Function.comp_apply,hl hy]

theorem physical_field (g : Geometry F A Z) (hz : ∀ x, Inside x → 0 < Z x)
    (hu : ∀ j, Poly 2 (u j)) {n : ℕ} (δ : Side I → ℝ) (c : Index I n → ℝ) :
    ∃ U, ∀ x, Inside x → Represents F (transport F Z u δ c) U x := by
  apply field_on_cell g hz
  intro x hx j
  obtain ⟨U,hU,hEq⟩ := transport_representation g (hz x hx).ne' hu δ c
  exact ((hU j).comp x ((point_contDiff g.shape).differentiable le_rfl x)).congr_of_eventuallyEq
    (hEq j)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.simplex_convex
#print axioms Kasumi.Simplex.simplex_compact
#print axioms Kasumi.Simplex.admissible_domain
#print axioms Kasumi.Simplex.single_chart
#print axioms Kasumi.Simplex.field_on_cell
#print axioms Kasumi.Simplex.physical_field
