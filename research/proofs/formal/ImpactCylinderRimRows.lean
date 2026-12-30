import ImpactCylinderRimDefect

/-! The five mechanical defects for one fixed test form a quadratic function
of the frame velocity when only total energy is measured. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Flow (Qty)

abbrev Rows := ℝ × Vec × ℝ

def testRows {I β : Type} [Fintype I] [Fintype β] (p : Flow.Mesh I)
    (W : β → Surface.Layer (Flow.State I)) (φ : Scalar) : Rows :=
  (totalDefect p W φ .energy,fun i => totalDefect p W φ (.impulse i),totalDefect p W φ .mass)

def energyOnly {I β : Type} [Fintype I] [Fintype β] (p : Flow.Mesh I)
    (W : β → Surface.Layer (Flow.State I)) (φ : Scalar) (v : Vec) :=
  totalDefect (Boost.mesh v p) (transportLayer v ∘ W) (φ ∘ Boost.pull v) .energy

def evaluate (x : Rows) (v : Vec) := x.1 + dot v v / 2 * x.2.2 + dot v x.2.1

theorem evaluated_zero (v : Vec) : evaluate 0 v = 0 := by simp [evaluate,dot]

theorem evaluated_origin (x : Rows) : evaluate x 0 = x.1 := by simp [evaluate,dot]

theorem evaluate_add (x y : Rows) (v : Vec) :
    evaluate (x+y) v = evaluate x v + evaluate y v := by
  simp only [evaluate,Prod.fst_add,Prod.snd_add,Contact.dot_add]
  ring

theorem evaluate_scale (a : ℝ) (x : Rows) (v : Vec) :
    evaluate (a • x) v = a * evaluate x v := by
  simp only [evaluate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,dot,Pi.smul_apply,Finset.mul_sum,
    mul_add]
  have he (i : Axis) : v i * (a * x.2.1 i) = a * (v i * x.2.1 i) := mul_left_comm _ _ _
  simp only [he]
  ring

def measurements {n : ℕ} (V : Fin n → Vec) : Rows →ₗ[ℝ] (Fin n → ℝ) where
  toFun := fun x j => evaluate x (V j)
  map_add' := fun x y => funext fun _ => evaluate_add x y _
  map_smul' := fun a x => funext fun _ => evaluate_scale a x _

theorem unseen_rows {n : ℕ} (hn : n < 5) (V : Fin n → Vec) :
    ∃ x : Rows, x ≠ 0 ∧ ∀ j, evaluate x (V j) = 0 := by
  by_contra! h
  have hi : Function.Injective (measurements V) := by
    intro x y he
    by_contra hxy
    obtain ⟨j,hj⟩ := h (x-y) (sub_ne_zero.mpr hxy)
    exact hj (congrFun (show measurements V (x-y) = 0 by rw [map_sub,he,sub_self]) j)
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  simp [Rows,Vec,Axis,Module.finrank_prod] at hr
  omega

variable {I β : Type} [Fintype I] [Fintype β] {p : Flow.Mesh I}
  {W : β → Surface.Layer (Flow.State I)} {φ : Scalar} {A : Set X}

theorem frame_quadratic (hp : Boost.Spatial p) (hc : Flow.SmoothFlux p)
    (hφ : Test φ) (v : Vec) : energyOnly p W φ v = evaluate (testRows p W φ) v :=
  total_defect_mix v W hp hc hφ .energy

theorem zero_tests_iff : Conserves p W A ↔
    ∀ ψ, Test ψ → tsupport ψ ⊆ A → testRows p W ψ = 0 := by
  rw [vanishing]
  refine forall_congr' fun ψ => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨hm,hp,he⟩
    exact Prod.ext he (Prod.ext (funext hp) hm)
  intro h
  exact ⟨congrArg (fun x : Rows => x.2.2) h,
    fun i => congrArg (fun x : Rows => x.2.1 i) h,congrArg Prod.fst h⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.evaluated_zero
#print axioms Kasumi.Impact.Atlas.Cylinder.evaluated_origin
#print axioms Kasumi.Impact.Atlas.Cylinder.evaluate_add
#print axioms Kasumi.Impact.Atlas.Cylinder.evaluate_scale
#print axioms Kasumi.Impact.Atlas.Cylinder.unseen_rows
#print axioms Kasumi.Impact.Atlas.Cylinder.frame_quadratic
#print axioms Kasumi.Impact.Atlas.Cylinder.zero_tests_iff
