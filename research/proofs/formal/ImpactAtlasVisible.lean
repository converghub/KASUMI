import ImpactAtlasDivergence

/-! Only visible parts of interfaces need to satisfy jump laws. Test functions
vanishing off an arbitrary observation set localize this reduction. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

open Function

variable {α : Type}

def OnEdges (P : Edge α → Prop) : Patch α → Set X → Prop
  | .leaf _, _ => True
  | .split g l r, A =>
    OnEdges P l (A ∩ side g (-1)) ∧ OnEdges P r (A ∩ side g 1) ∧
    ∀ᵐ y ∂volume, face g y ∈ A → P (meet g l r y)

def OnBulk (P : α → X → Prop) (p : Patch α) (A : Set X) :=
  ∀ᵐ x ∂volume, x ∈ A → P (select p x) x

def surface (p : Patch α) (F : Edge α → ℝ) := account 0 F p

variable {p : Patch α} {A : Set X} {P Q : Edge α → Prop} {φ : Scalar}

theorem edges_mono (h : OnEdges P p A) (u : ∀ e, P e → Q e) : OnEdges Q p A := by
  induction p generalizing A with
  | leaf a => trivial
  | split g l r hl hr =>
    rw [OnEdges] at h ⊢
    exact ⟨hl h.1,hr h.2.1,h.2.2.mono fun _ he hy => u _ (he hy)⟩

theorem inside {B : Set X} (hs : support φ ⊆ A) :
    support (B.indicator φ) ⊆ A ∩ B := by
  intro x hx
  by_cases h : x ∈ B
  · exact ⟨hs (show x ∈ support φ by simpa [h] using hx),h⟩
  exact (hx (indicator_of_not_mem h _)).elim

theorem if_outside {x : X} (hs : support φ ⊆ A) (hx : x ∉ A) : φ x = 0 :=
  not_ne_iff.mp (fun h => hx (hs h))

theorem agree_surface {F G : Edge α → ℝ} (h : OnEdges (fun e => F e = G e) p A)
    (hs : support φ ⊆ A) : surface p F φ = surface p G φ := by
  induction p generalizing A φ with
  | leaf a => rfl
  | split g l r hl hr =>
    rw [OnEdges] at h
    change surface l F _ + surface r F _ + area g (F ∘ meet g l r) φ =
      surface l G _ + surface r G _ + area g (G ∘ meet g l r) φ
    rw [hl h.1 (inside hs),hr h.2.1 (inside hs)]
    congr 1
    apply integral_congr_ae
    filter_upwards [h.2.2] with y hy
    by_cases he : face g y ∈ A
    · simp only [comp_apply,hy he]
    simp only [if_outside hs he,mul_zero]

theorem surface_leaf (a : α) (F : Edge α → ℝ) (φ : Scalar) :
    surface (.leaf a) F φ = 0 := by
  simp [surface,account,volumeTerm]

theorem surface_split (g : Graph) (l r : Patch α) (F : Edge α → ℝ) (φ : Scalar) :
    surface (.split g l r) F φ = surface l F ((side g (-1)).indicator φ) +
      surface r F ((side g 1).indicator φ) + area g (F ∘ meet g l r) φ := rfl

theorem surface_empty (p : Patch α) (F : Edge α → ℝ) : surface p F 0 = 0 := by
  induction p with
  | leaf a => exact surface_leaf _ _ _
  | split g l r hl hr => simp [surface_split,hl,hr,area]

theorem surface_zero (p : Patch α) (φ : Scalar) : surface p 0 φ = 0 := by
  induction p generalizing φ with
  | leaf a => exact surface_leaf _ _ _
  | split g l r hl hr => simp [surface_split,hl,hr,area]

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.edges_mono
#print axioms Kasumi.Impact.Atlas.inside
#print axioms Kasumi.Impact.Atlas.if_outside
#print axioms Kasumi.Impact.Atlas.agree_surface
#print axioms Kasumi.Impact.Atlas.surface_leaf
#print axioms Kasumi.Impact.Atlas.surface_split
#print axioms Kasumi.Impact.Atlas.surface_empty
#print axioms Kasumi.Impact.Atlas.surface_zero
