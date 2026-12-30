import ImpactAtlasGlue

/-! An unrestricted finite binary arrangement. Terminal objects need no
measurable structure. All measurability comes from the scalar observables. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

inductive Patch (α : Type) where
  | leaf (a : α)
  | split (g : Graph) (l r : Patch α)

variable {α : Type}

def Every (P : α → Prop) : Patch α → Prop
  | .leaf a => P a
  | .split _ l r => Every P l ∧ Every P r

def select : Patch α → X → α
  | .leaf a, _ => a
  | .split g l r, x => if level g x ≤ 0 then select l x else select r x

def near (g : Graph) (s : ℝ) : Patch α → Vec → α
  | .leaf a, _ => a
  | .split p l r, y => if look g p s y ≤ 0 then near g s l y else near g s r y

theorem every_mono {p : Patch α} {P Q : α → Prop} (h : Every P p)
    (f : ∀ a, P a → Q a) : Every Q p := by
  induction p with
  | leaf a => exact f a h
  | split g l r hl hr =>
    rw [Every] at h ⊢
    exact ⟨hl h.1,hr h.2⟩

theorem every_select {p : Patch α} {P : α → Prop} (h : Every P p) (x : X) :
    P (select p x) := by
  induction p with
  | leaf a => exact h
  | split g l r hl hr =>
    rw [Every] at h
    rw [select]
    split
    · exact hl h.1
    exact hr h.2

theorem select_nice {p : Patch α} {f : α → Scalar} (h : Every (fun a => Nice (f a)) p) :
    Nice (fun x => f (select p x) x) := by
  induction p with
  | leaf a => exact h
  | split g l r hl hr =>
    rw [Every] at h
    have hc : MeasurableSet {x | level g x ≤ 0} :=
      (isClosed_le (level_smooth g).continuous continuous_const).measurableSet
    have e : (fun x => f (select (.split g l r) x) x) =
        {x | level g x ≤ 0}.piecewise (fun x => f (select l x) x)
          (fun x => f (select r x) x) := by
      funext x
      simp only [select,piecewise,mem_setOf_eq]
      split <;> rfl
    rw [e]
    exact Nice.choose hc (hl h.1) (hr h.2)

variable (g : Graph) (s : ℝ)

theorem near_nice {p : Patch α} {f : α → Vec → ℝ}
    (h : Every (fun a => Nice (f a)) p) :
    Nice (fun y => f (near g s p y) y) := by
  induction p with
  | leaf a => exact h
  | split q l r hl hr =>
    rw [Every] at h
    have hc : MeasurableSet {y | look g q s y ≤ 0} :=
      measurableSet_le (look_meas g q s) measurable_const
    have e : (fun y => f (near g s (.split q l r) y) y) =
        {y | look g q s y ≤ 0}.piecewise (fun y => f (near g s l y) y)
          (fun y => f (near g s r y) y) := by
      funext y
      simp only [near,piecewise,mem_setOf_eq]
      split <;> rfl
    rw [e]
    exact Nice.choose hc (hl h.1) (hr h.2)

theorem approach (hs : Sign s) (p : Patch α) :
    ∀ᵐ y ∂volume, ∀ᶠ t in 𝓝[>] 0, select p (offset g y (s*t)) = near g s p y := by
  induction p with
  | leaf a => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
  | split q l r hl hr =>
    filter_upwards [side_limit g q s hs,hl,hr] with y hy hy₁ hy₂
    filter_upwards [hy,hy₁,hy₂] with t ht ht₁ ht₂
    simp only [select,near,ht.1,ht₁,ht₂]

theorem adjacent (hs : Sign s) {p : Patch α} {f : α → Scalar}
    (h : Every (fun a => Continuous (f a)) p) :
    Trace g s (fun x => f (select p x) x) (fun y => f (near g s p y) (face g y)) := by
  filter_upwards [approach g s hs p] with y hy
  obtain ⟨t,ht⟩ := hy.exists
  have hc : Continuous (f (near g s p y)) := by
    rw [←ht]
    exact every_select h _
  refine ((hc.tendsto _).comp (step g s y)).congr' ?_
  filter_upwards [hy] with u hu
  simp only [Function.comp_apply,hu]

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.every_mono
#print axioms Kasumi.Impact.Atlas.every_select
#print axioms Kasumi.Impact.Atlas.select_nice
#print axioms Kasumi.Impact.Atlas.near_nice
#print axioms Kasumi.Impact.Atlas.approach
#print axioms Kasumi.Impact.Atlas.adjacent
