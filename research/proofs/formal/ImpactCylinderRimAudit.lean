import ImpactCylinderRimRealize
import ImpactCylinderRimTetra

/-! Adaptive audits may inspect the entire distribution in each chosen
frame. Four queries still fail, even on smooth bulk states of a fixed gas. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

abbrev Observation := {φ : Scalar // Test φ} → ℝ

def observed (l r : Gas) (v : Vec) : Observation :=
  fun ψ => energyOnly (trialPair l r) bare ψ.1 v

/-- An audit may stop early. Each frame is chosen after seeing all previous responses. -/
inductive Audit (α : Type) : ℕ → Type
  | finish {n : ℕ} (result : α) : Audit α n
  | ask {n : ℕ} (v : Vec) (next : Observation → Audit α n) : Audit α (n+1)

variable {α : Type} {n : ℕ}

def perform (F : Vec → Observation) : {d : ℕ} → Audit α d → α
  | _,.finish a => a
  | _,.ask v next => perform F (next (F v))

def zeroRoute : {d : ℕ} → Audit α d → Fin d → Vec
  | _,.finish _ => 0
  | _,.ask v next => Fin.cons v (zeroRoute (next 0))

theorem zero_path (F : Vec → Observation) (s : Audit α n) (h : ∀ i, F (zeroRoute s i) = 0) :
    perform F s = perform 0 s := by
  induction s with
  | finish => rfl
  | ask v next ih =>
    have hv : F v = 0 := h 0
    rw [perform,hv,perform]
    exact ih 0 fun i => by simpa [zeroRoute] using h i.succ

theorem adaptive_obstruction (hn : n < 5) (s : Audit α n) (g : Gas) :
    ∃ l r : Gas, Conserves (trialPair g g) bare univ ∧
      ¬ Conserves (trialPair l r) bare univ ∧
      perform (observed l r) s = perform (observed g g) s := by
  obtain ⟨x,hx,he⟩ := unseen_rows hn (zeroRoute s)
  obtain ⟨r,l,hf⟩ := every_jump x
  refine ⟨l,r,(trial_iff g g).mpr (sub_self _),?_,?_⟩
  · rw [trial_iff,realization,hf]
    exact hx
  refine (zero_path _ _ ?_).trans (zero_path _ _ ?_).symm
  · intro i
    funext ψ
    exact (trial_reading l r ψ.2 _).trans (by rw [realization,hf,he,mul_zero]; rfl)
  intro i
  funext ψ
  exact (trial_reading g g ψ.2 _).trans
    (by rw [realization,sub_self,evaluated_zero,mul_zero]; rfl)

theorem insufficient (hn : n < 5) (s : Audit Bool n) :
    ¬ ∀ l r, perform (observed l r) s = true ↔ Conserves (trialPair l r) bare univ := by
  intro h
  let g : Gas := ⟨1,1,Resolved.axis,one_pos,one_pos,by simp [Resolved.axis,Resolved.axialVector]⟩
  obtain ⟨l,r,hg,hb,he⟩ := adaptive_obstruction hn s g
  exact hb ((h l r).mp (he.trans ((h g g).mpr hg)))

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.zero_path
#print axioms Kasumi.Impact.Atlas.Cylinder.adaptive_obstruction
#print axioms Kasumi.Impact.Atlas.Cylinder.insufficient
